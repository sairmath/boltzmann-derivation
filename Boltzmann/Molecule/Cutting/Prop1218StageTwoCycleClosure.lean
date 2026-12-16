module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoBoundaryMarks
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoRegionClosure

/-!
# Exact closure at the actual pre-single-component cut

The good closure is fixed at one cycle's entry state. Its endpoint is the
original region prefix before single-component DOWN, rather than the full
cycle endpoint. The source consumers below retain the original recorded
pieces and use the full boundary theorem at that actual prefix endpoint.

At this full closure the boundary atoms originally have degree four.
Consequently each becomes a new degree-three atom, and no old degree-three
boundary loss remains. This is the precise marked-set preparation for
Proposition 13.7; its remote pair charge and positive gain are separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- When the complete cut has old degree-four boundary, its marked-set
difference contains precisely the surviving old marks and the full boundary.
The good-closure consumer supplies this boundary condition from source data. -/
theorem p1218_boundary_degreeThree_eq_of_old_four
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {B : Finset M.Atom} (subset : B ⊆ U.lower) (nonempty : B.Nonempty)
    (connected : ∀ a b : M.AtomIn B,
      M.proposition1218SameOvComponentWithin U.state B a b)
    (boundaryFour : ∀ q ∈ M.proposition1218StageTwoOvBoundary U.state U.lower B,
      M.degreeIn U.state q = 4) :
    M.proposition1218StageTwoDegreeThree (U.state \ B) (U.lower \ B) =
      (M.proposition1218StageTwoDegreeThree U.state U.lower \ B) ∪
        M.proposition1218StageTwoOvBoundary U.state U.lower B := by
  classical
  let G := M.proposition1218StageTwoDegreeThree U.state U.lower
  let Q := M.proposition1218StageTwoOvBoundary U.state U.lower B
  have outside : ∀ q ∈ G, q ∉ Q := by
    intro q marked boundary
    have three := (Finset.mem_filter.mp marked).2
    have four := boundaryFour q boundary
    omega
  have old : G \ (B ∪ Q) = G \ B := by
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun h => ⟨h.1, fun hb => h.2 (Or.inl hb)⟩,
      fun h => ⟨h.1, fun member => member.elim h.2 (outside q h.1)⟩⟩
  have new : Q ∩ M.proposition1218StageTwoDegreeFour U.state U.lower = Q := by
    apply Finset.inter_eq_left.mpr
    intro q boundary
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp (p1218_stageTwoOvBoundary_subset _ _ _ boundary)).1,
        boundaryFour q boundary⟩
  have result := p1218_boundary_degreeThree_set hpath hacyclic hreg hnoTwo
    forest hno (Finset.Subset.refl U.lower) subset nonempty connected
  change _ = (G \ (B ∪ Q)) ∪
    (Q ∩ M.proposition1218StageTwoDegreeFour U.state U.lower) at result
  rw [old, new] at result
  exact result

/-- The same full cut exchanges the removed old marks for its boundary
atoms. This uses balanced natural-number counts, without subtraction. -/
theorem p1218_boundary_degreeThree_card_of_old_four
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {B : Finset M.Atom} (subset : B ⊆ U.lower) (nonempty : B.Nonempty)
    (connected : ∀ a b : M.AtomIn B,
      M.proposition1218SameOvComponentWithin U.state B a b)
    (boundaryFour : ∀ q ∈ M.proposition1218StageTwoOvBoundary U.state U.lower B,
      M.degreeIn U.state q = 4) :
    (M.proposition1218StageTwoDegreeThree (U.state \ B) (U.lower \ B)).card +
      (M.proposition1218StageTwoDegreeThree U.state U.lower ∩ B).card =
      (M.proposition1218StageTwoDegreeThree U.state U.lower).card +
        (M.proposition1218StageTwoOvBoundary U.state U.lower B).card := by
  classical
  let G := M.proposition1218StageTwoDegreeThree U.state U.lower
  let Q := M.proposition1218StageTwoOvBoundary U.state U.lower B
  have disjoint : Disjoint (G \ B) Q := by
    apply Finset.disjoint_left.mpr
    intro q marked boundary
    have three := (Finset.mem_filter.mp (Finset.mem_sdiff.mp marked).1).2
    have four := boundaryFour q boundary
    omega
  have result := congrArg Finset.card
    (p1218_boundary_degreeThree_eq_of_old_four hpath hacyclic hreg hnoTwo
      forest hno subset nonempty connected boundaryFour)
  change _ = ((G \ B) ∪ Q).card at result
  rw [Finset.card_union_of_disjoint disjoint] at result
  have split := Finset.card_sdiff_add_card_inter G B
  change _ + (G ∩ B).card = G.card + Q.card
  omega

/-- Facts attached to the literal prefix and suffix of an existing cycle.
This is an output of the original trace, not an input to its execution.
The marked carrier and the good closure are fixed at this cycle's entry. -/
structure proposition1218StageTwoCyclePrefix (M : RawIncidence)
    (U : M.proposition1217UD) (S : Finset M.Atom)
    (steps : List (Finset M.Atom × Finset M.Atom)) (T : Finset M.Atom) where
  subset : S ⊆ U.state
  region : Finset M.Atom
  anchor : M.Atom
  selection : M.proposition1218StageTwoInitialSelection (U.restrictTo S subset) region anchor
  preSingle : M.proposition1217Run
  singles : M.proposition1217Run
  prefixStart : preSingle.start = S
  prefixEnd : preSingle.remaining =
    S \ M.proposition1218StageTwoGoodClosure S (U.lower ∩ S) region
  singlesStart : singles.start = preSingle.remaining
  singlesEnd : singles.remaining = T
  pieces : steps = preSingle.steps ++ singles.steps
  prefixCuts : ∀ sa ∈ preSingle.steps,
    sa.2 ⊆ M.proposition1218StageTwoGoodClosure S (U.lower ∩ S) region
  prefixNoBottom : M.NoCBottomFixedEndIn preSingle.remaining ((U.lower ∩ S) ∩ preSingle.remaining)
  prefixNoTwo : ∀ a ∈ (U.lower ∩ S) ∩ preSingle.remaining, M.degreeIn preSingle.remaining a ≠ 2
  singlesTrace : M.proposition1218StageTwoSingleComponentsTrace U
    (M.proposition1218StageTwoLargeCarrier U.state U.lower)
    preSingle.remaining singles.steps T
  closureSubsetComponent : M.proposition1218StageTwoGoodClosure S (U.lower ∩ S) region ⊆
    M.proposition1218StageTwoLowerComponent S (U.lower ∩ S) anchor
  boundaryFour : ∀ q ∈ M.proposition1218StageTwoOvBoundary S (U.lower ∩ S)
      (M.proposition1218StageTwoGoodClosure S (U.lower ∩ S) region),
    M.degreeIn S q = 4
  componentBijection : Function.Bijective
    (M.proposition1218StageTwoBoundaryMap S
      (M.proposition1218StageTwoLowerComponent S (U.lower ∩ S) anchor)
      (M.proposition1218StageTwoGoodClosure S (U.lower ∩ S) region))
  newlyFixed : ∀ q ∈ M.proposition1218StageTwoOvBoundary S
      (M.proposition1218StageTwoLowerComponent S (U.lower ∩ S) anchor)
      (M.proposition1218StageTwoGoodClosure S (U.lower ∩ S) region),
    ∀ r ∈ M.proposition1218StageTwoLowerComponent preSingle.remaining
      (M.proposition1218StageTwoLowerComponent S (U.lower ∩ S) anchor \
        M.proposition1218StageTwoGoodClosure S (U.lower ∩ S) region) q,
      (M.newlyFixedPortsAt S preSingle.remaining r).card = if r = q then 1 else 0
  markedSet : M.proposition1218StageTwoDegreeThree preSingle.remaining
      ((U.lower ∩ S) \ M.proposition1218StageTwoGoodClosure S (U.lower ∩ S) region) =
    (M.proposition1218StageTwoDegreeThree S (U.lower ∩ S) \
      M.proposition1218StageTwoGoodClosure S (U.lower ∩ S) region) ∪
        M.proposition1218StageTwoOvBoundary S (U.lower ∩ S)
          (M.proposition1218StageTwoGoodClosure S (U.lower ∩ S) region)
  markedCount : (M.proposition1218StageTwoDegreeThree preSingle.remaining
      ((U.lower ∩ S) \ M.proposition1218StageTwoGoodClosure S (U.lower ∩ S) region)).card +
      (M.proposition1218StageTwoDegreeThree S (U.lower ∩ S) ∩
        M.proposition1218StageTwoGoodClosure S (U.lower ∩ S) region).card =
    (M.proposition1218StageTwoDegreeThree S (U.lower ∩ S)).card +
      (M.proposition1218StageTwoOvBoundary S (U.lower ∩ S)
        (M.proposition1218StageTwoGoodClosure S (U.lower ∩ S) region)).card

/-- Recover the exact pre-single endpoint of the given actual cycle.
The prefix is precisely its recorded I followed by Q; the original D is
retained. No execution, endpoint or charge is selected independently. -/
theorem p1218_regionCycle_prefix_exact_closure
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218StageTwoRegionCycleTrace U S steps T) :
    Nonempty (M.proposition1218StageTwoCyclePrefix U S steps T) := by
  classical
  cases trace with
  | @mk A cutSet n P I Q D cuts subset selection _ ready first _ head sweep _
      cleanup istart isteps _ qstart regions regionDone regionTerminal dstart singles =>
      let W := U.restrictTo S subset
      have currentForest : M.IsForestIn hbond W.lower :=
        M.opt1_isForestIn_of_subset hbond Finset.inter_subset_left forest
      have currentNoReverse := p1218_noReverse_restrictTo subset hno
      have currentTerminal : ∀ a ∈ W.lower ∩ Q.remaining,
          M.degreeIn Q.remaining a ≠ 2 := by
        intro a ha
        exact regionTerminal a (Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).1,
            (Finset.mem_inter.mp ha).2⟩)
      obtain ⟨finished, confined, noBottom⟩ := p1218_region_prefix_closure
        hpath hacyclic hreg htop hbottom hnoTwo hbond currentForest currentNoReverse
        selection ready first head sweep cleanup isteps regions regionDone currentTerminal
      let J := I.appendRun Q qstart
      have jremaining : J.remaining = Q.remaining := I.appendRun_remaining Q qstart
      have exactEnd : J.remaining =
          S \ M.proposition1218StageTwoGoodClosure S (U.lower ∩ S) A :=
        jremaining.trans finished
      have aLower : A ⊆ W.lower := selection.region.subsetLarge.trans
        (p1218_componentHull_subset W.state W.lower _)
      have aNonempty : A.Nonempty := ⟨n, selection.anchor_mem⟩
      have closureLower := p1218_goodClosure_subset (S := W.state) aLower
      have closureNonempty := p1218_goodClosure_nonempty (S := W.state) (L := W.lower) aNonempty
      have closureConnected := p1218_goodClosure_connected
        (L := W.lower) hpath selection.region.connected
      have initialNoBottom := p1218_nextAnchor_noBottom htop hbottom
        (p1218_nextAnchor_of_initialSelection selection)
      have boundaryFour : ∀ q ∈ M.proposition1218StageTwoOvBoundary W.state W.lower
          (M.proposition1218StageTwoGoodClosure W.state W.lower A),
          M.degreeIn W.state q = 4 := by
        intro q member
        exact p1218_goodClosure_boundary_degree_four hpath hacyclic hreg htop hbottom
          (proposition1217_lower_subset_state W) initialNoBottom ready member
      have closureComponent := p1218_goodClosure_subset_component hpath currentNoReverse
        (p1218_initialSelection_subset_component selection)
      refine ⟨{
        subset := subset
        region := A
        anchor := n
        selection := selection
        preSingle := J
        singles := D
        prefixStart := istart
        prefixEnd := exactEnd
        singlesStart := dstart.trans jremaining.symm
        singlesEnd := rfl
        pieces := rfl
        prefixCuts := confined
        prefixNoBottom := ?_
        prefixNoTwo := ?_
        singlesTrace := ?_
        closureSubsetComponent := closureComponent
        boundaryFour := boundaryFour
        componentBijection := ?_
        newlyFixed := ?_
        markedSet := ?_
        markedCount := ?_ }⟩
      · simpa only [jremaining, W, p1218_restrictTo_lower] using noBottom
      · simpa only [jremaining, W, p1218_restrictTo_lower] using currentTerminal
      · rw [jremaining]
        exact singles
      · exact p1218_componentBoundaryMap_bijective hpath hnoTwo hbond currentForest
          currentNoReverse (aLower selection.anchor_mem) closureComponent
          closureNonempty closureConnected
      · intro q member r inComponent
        rw [exactEnd] at inComponent ⊢
        exact p1218_boundaryComponent_newlyFixed_card hpath hacyclic hreg hnoTwo hbond
          currentForest currentNoReverse (p1218_lowerComponent_subset W.state W.lower n)
          closureComponent closureNonempty closureConnected member inComponent
      · rw [exactEnd]
        exact p1218_boundary_degreeThree_eq_of_old_four hpath hacyclic hreg hnoTwo
          currentForest currentNoReverse closureLower closureNonempty closureConnected boundaryFour
      · rw [exactEnd]
        exact p1218_boundary_degreeThree_card_of_old_four hpath hacyclic hreg hnoTwo
          currentForest currentNoReverse closureLower closureNonempty closureConnected boundaryFour

/-- Literal decomposition preserves the counters of the same original
cycle, independently of how its two recorded parts were constructed. -/
theorem p1218_cyclePrefix_counts {U : M.proposition1217UD}
    {S T : Finset M.Atom} (R : M.proposition1217Run)
    (data : M.proposition1218StageTwoCyclePrefix U S R.steps T) :
    R.fourCount = data.preSingle.fourCount + data.singles.fourCount ∧
      R.thirtyThreeACount = data.preSingle.thirtyThreeACount + data.singles.thirtyThreeACount := by
  classical
  constructor
  · unfold proposition1217Run.fourCount
    simpa only [List.countP_append] using congrArg
      (List.countP fun sa : Finset M.Atom × Finset M.Atom => decide (M.PieceIsFour sa.1 sa.2))
      data.pieces
  · unfold proposition1217Run.thirtyThreeACount
    simpa only [List.countP_append] using congrArg
      (List.countP fun sa : Finset M.Atom × Finset M.Atom =>
        decide (M.PieceIsThirtyThreeA sa.1 sa.2)) data.pieces

/-- The existing large trace decorated with the proved exact prefixes.
Its states and step lists are unchanged; no new execution is selected. -/
inductive proposition1218StageTwoClosureTrace (M : RawIncidence)
    (U : M.proposition1217UD) :
    Finset M.Atom → List (Finset M.Atom × Finset M.Atom) → Finset M.Atom → Prop
  | nil {S : Finset M.Atom}
      (empty : M.proposition1218StageTwoLargeCarrier U.state U.lower ∩ S = ∅) :
      proposition1218StageTwoClosureTrace M U S [] S
  | cons {S next T : Finset M.Atom}
      {steps rest : List (Finset M.Atom × Finset M.Atom)}
      (cycle : M.proposition1218StageTwoRegionCycleTrace U S steps next)
      (data : M.proposition1218StageTwoCyclePrefix U S steps next)
      (tail : proposition1218StageTwoClosureTrace M U next rest T) :
      proposition1218StageTwoClosureTrace M U S (steps ++ rest) T

/-- Every cycle of the given large execution receives its own entry-state
closure facts. Induction only reads the old trace and never reruns selection. -/
theorem p1218_largeTrace_exact_closure
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218StageTwoLargeTrace U S steps T) :
    M.proposition1218StageTwoClosureTrace U S steps T := by
  induction trace with
  | nil empty => exact .nil empty
  | cons cycle _ ih =>
      obtain ⟨data⟩ := p1218_regionCycle_prefix_exact_closure
        hpath hacyclic hreg htop hbottom hnoTwo hbond forest hno cycle
      exact .cons cycle data ih

/-- The same Stage 1 and complete original-H execution retain every
previous estimate and recorded piece, now with exact pre-single closure,
component and mark facts for each of their actual cycles. -/
theorem proposition1218_stageOne_exists_source_cycle_closure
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
          (M.proposition1218StageTwoLargeCarrier V.state V.lower))).sum ∧
      M.proposition1218StageTwoClosureTrace V V.state Q.steps Q.remaining := by
  obtain ⟨R, V, Q, E, start, remaining, subset, upper, lower, canonical, noSeeds,
    four, full, good, statistics, qstart, qend, trace, cuts, keepUpper, noTop,
    noBottom, terminal, shapes, qfour, qpair, estart, esteps, eend, efour, epair,
    samePieces, legal, balance, ovBound⟩ :=
    proposition1218_stageOne_exists_source_boundary_marks hpath hacyclic hreg htop hbottom
      hnoTwo U red small constants
  have closure := p1218_largeTrace_exact_closure hpath hacyclic hreg htop hbottom
    hnoTwo hbond canonical.1.2.1 canonical.1.2.2.2.2 trace
  exact ⟨R, V, Q, E, start, remaining, subset, upper, lower, canonical, noSeeds,
    four, full, good, statistics, qstart, qend, trace, cuts, keepUpper, noTop,
    noBottom, terminal, shapes, qfour, qpair, estart, esteps, eend, efour, epair,
    samePieces, legal, balance, ovBound, closure⟩

end Boltzmann.Molecule.RawIncidence

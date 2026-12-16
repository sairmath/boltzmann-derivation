module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoRestoredSigma
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoPositivePair

/-!
# Restored-state census on the original selected-region cycles

The same chronological contact records now meet the original A on their
chosen whole segments. At every literal prefix of the same J, restoring
S minus A preserves intactness on every segment meeting A. The genuine
A Two cuts and internal 33A cuts therefore have an exact signed census:
twice their sum is the change of the original whole-state sigmaTwo from
S to S minus A.

The original contact assignment, J, D and positive pair count are retained.
The source producer is called once. The endpoint difference has not yet
been bounded numerically, and no unweighted linear bound on good-component
count is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A census certificate indexed by the existing contact data, so the
original choices, chronological indices and prefix Run cannot be replaced. -/
structure proposition1218StageTwoCycleCensus (M : RawIncidence)
    (U : M.proposition1217UD) (S : Finset M.Atom)
    (steps : List (Finset M.Atom × Finset M.Atom)) (T : Finset M.Atom)
    (data : M.proposition1218StageTwoCycleRemoteCharge U S steps T) : Prop where
  contactInRegion :
    ∀ c : ↥(M.proposition1218StageTwoRemoteComponents S (U.lower ∩ S) data.region),
      ((data.contacts c).cut.2 ∩ data.region ∩ M.segmentAtoms
        (M.proposition1218StageTwoRemoteChoice S (U.lower ∩ S) data.region c).edge).Nonempty
  prefixIntact : ∀ before after,
    data.preSingle.steps = before ++ after → ∀ e,
      (∃ a ∈ data.region, a ∈ M.segmentAtoms e) →
      (M.SegmentIntact (M.proposition1217Remaining data.preSingle.start before) e ↔
        M.SegmentIntact (M.proposition1218StageTwoRestoredState S data.region
          (M.proposition1217Remaining data.preSingle.start before)) e)
  twoPairCensus : M.sigmaTwo (S \ data.region) = M.sigmaTwo S +
    2 * ((M.proposition1218StageTwoRegionTwoCount data.region data.preSingle +
      M.proposition1218StageTwoInternalPairCount data.region data.preSingle : ℕ) : ℤ)

/-- The old source geometry and actual actions construct all three census
conclusions on the already produced J and its existing contacts. -/
theorem p1218_cycleRemoteCharge_census
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (data : M.proposition1218StageTwoCycleRemoteCharge U S steps T)
    (ready : ∀ a ∈ U.lower ∩ S, M.degreeIn S a ≠ 2) :
    M.proposition1218StageTwoCycleCensus U S steps T data := by
  classical
  let W := U.restrictTo S data.subset
  have currentForest : M.IsForestIn hbond W.lower :=
    M.opt1_isForestIn_of_subset hbond Finset.inter_subset_left forest
  have currentNoReverse := p1218_noReverse_restrictTo data.subset hno
  have regionLower : data.region ⊆ W.lower := data.selection.region.subsetLarge.trans
    (p1218_componentHull_subset W.state W.lower _)
  have connected : ∀ x y : M.AtomIn data.region,
      M.proposition1218SameOvComponentWithin W.state data.region x y :=
    fun x y => p1218_postCutSameComponent_ovConnected hpath
      (data.selection.region.connected x y)
  have currentReady : ∀ a ∈ W.lower, M.degreeIn W.state a ≠ 2 := ready
  refine ⟨?_, ?_, ?_⟩
  · intro c
    let attachment := M.proposition1218StageTwoRemoteChoice S (U.lower ∩ S) data.region c
    let contact := data.contacts c
    exact p1218_region_firstTouch_meets_region hpath hreg hnoTwo hbond
      currentForest currentNoReverse regionLower connected currentReady
      attachment.intact ⟨attachment.regionAtom, attachment.region_mem,
        attachment.region_mem_segment⟩ data.preSingle data.prefixStart data.actions
      contact.pieces contact.earlier contact.state contact.intact contact.touch
  · intro before after pieces e meets
    exact p1218_region_prefix_restored_intact hpath hreg hnoTwo hbond
      currentForest currentNoReverse regionLower connected currentReady
      data.preSingle data.prefixStart data.actions pieces meets
  · have count := p1218_regionRun_restored_sigma hpath hacyclic hreg hnoTwo hbond
      currentForest currentNoReverse regionLower connected currentReady
      data.preSingle data.prefixStart data.actions
    have exhausted : data.region ∩ data.preSingle.remaining = ∅ := by
      rw [data.prefixEnd]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a member
      obtain ⟨inside, survives⟩ := Finset.mem_inter.mp member
      exact (Finset.mem_sdiff.mp survives).2
        (p1218_subset_goodClosure S (U.lower ∩ S) data.region inside)
    change M.sigmaTwo (M.proposition1218StageTwoRestoredState S data.region
      data.preSingle.remaining) = M.sigmaTwo S + _ at count
    simpa only [proposition1218StageTwoRestoredState, exhausted, Finset.union_empty] using count

/-- The signed endpoint difference is exactly twice the two actual counters
on the same existing prefix. No truncated natural subtraction occurs. -/
theorem p1218_cycleCensus_difference {U : M.proposition1217UD}
    {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    {data : M.proposition1218StageTwoCycleRemoteCharge U S steps T}
    (census : M.proposition1218StageTwoCycleCensus U S steps T data) :
    M.sigmaTwo (S \ data.region) - M.sigmaTwo S =
      2 * ((M.proposition1218StageTwoRegionTwoCount data.region data.preSingle +
        M.proposition1218StageTwoInternalPairCount data.region data.preSingle : ℕ) : ℤ) := by
  have count := census.twoPairCensus
  omega

/-- Every original positive-pair cycle keeps its contact data and gains the
exact restored-state census on that same prefix. -/
inductive proposition1218StageTwoCensusTrace (M : RawIncidence)
    (U : M.proposition1217UD) :
    Finset M.Atom → List (Finset M.Atom × Finset M.Atom) → Finset M.Atom → Prop
  | nil {S : Finset M.Atom}
      (empty : M.proposition1218StageTwoLargeCarrier U.state U.lower ∩ S = ∅) :
      proposition1218StageTwoCensusTrace M U S [] S
  | cons {S next T : Finset M.Atom}
      {steps rest : List (Finset M.Atom × Finset M.Atom)}
      (cycle : M.proposition1218StageTwoRegionCycleTrace U S steps next)
      (data : M.proposition1218StageTwoCycleRemoteCharge U S steps next)
      (positive : 1 ≤ data.preSingle.thirtyThreeACount)
      (census : M.proposition1218StageTwoCycleCensus U S steps next data)
      (tail : proposition1218StageTwoCensusTrace M U next rest T) :
      proposition1218StageTwoCensusTrace M U S (steps ++ rest) T

/-- Decorate the existing positive-pair trace without executing another
region choice or replacing any actual contact assignment. -/
theorem p1218_positivePairTrace_census
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218StageTwoPositivePairTrace U S steps T) :
    M.proposition1218StageTwoCensusTrace U S steps T := by
  induction trace with
  | nil empty => exact .nil empty
  | cons cycle data positive _ ih =>
      exact .cons cycle data positive
        (p1218_cycleRemoteCharge_census hpath hacyclic hreg hnoTwo hbond
          forest hno data (p1218_regionCycle_ready cycle)) ih

/-- The same source execution retains all previous results, including the
independent positive pair branch, and gains its exact regional census. -/
theorem proposition1218_stageOne_exists_source_cycle_census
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
      M.proposition1218StageTwoClosureTrace V V.state Q.steps Q.remaining ∧
      M.proposition1218StageTwoRemoteTrace V V.state Q.steps Q.remaining ∧
      M.proposition1218StageTwoPositivePairTrace V V.state Q.steps Q.remaining ∧
      M.proposition1218StageTwoCensusTrace V V.state Q.steps Q.remaining := by
  obtain ⟨R, V, Q, E, start, remaining, subset, upper, lower, canonical, noSeeds,
    four, full, good, statistics, qstart, qend, trace, cuts, keepUpper, noTop,
    noBottom, terminal, shapes, qfour, qpair, estart, esteps, eend, efour, epair,
    samePieces, legal, balance, ovBound, closure, remote, positive⟩ :=
    proposition1218_stageOne_exists_source_positive_pair hpath hacyclic hreg htop hbottom
      hnoTwo U red small constants
  have census := p1218_positivePairTrace_census hpath hacyclic hreg hnoTwo hbond
    canonical.1.2.1 canonical.1.2.2.2.2 positive
  exact ⟨R, V, Q, E, start, remaining, subset, upper, lower, canonical, noSeeds,
    four, full, good, statistics, qstart, qend, trace, cuts, keepUpper, noTop,
    noBottom, terminal, shapes, qfour, qpair, estart, esteps, eend, efour, epair,
    samePieces, legal, balance, ovBound, closure, remote, positive, census⟩

end Boltzmann.Molecule.RawIncidence

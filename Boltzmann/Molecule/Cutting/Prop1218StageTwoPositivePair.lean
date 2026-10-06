module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoRegionSigma
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoNoPair
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoRemoteCharge

/-!
# A positive actual pair count in every original region cycle

This is the independent positive branch of (13.9), in the proof of
Proposition 13.7. The original two-mark region is measured using its
whole-state degrees and its literal intact internal bonds. Its signed
local census is initially at most minus one. If the same recorded region
prefix had no pair, its actual negative partner tests would exclude the
first degree-two atom, so every cut would be a degree-three singleton in A.
The local census could then only decrease. The exact existing endpoint
removes A, where the census is zero, a contradiction.

All counts belong to the already recorded J = I followed by Q. The original
single-component suffix D and the source runs are retained. This proves
positivity, not the remaining aggregate linear bound on good components.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The entry no-two condition is read from the actual cycle constructor. -/
theorem p1218_regionCycle_ready {U : M.proposition1217UD} {S T : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (cycle : M.proposition1218StageTwoRegionCycleTrace U S steps T) :
    ∀ a ∈ U.lower ∩ S, M.degreeIn S a ≠ 2 := by
  cases cycle
  assumption

/-- Every already constructed contact prefix has an actual 33A cut.
The auxiliary signed census is proved from source ports and bonds, rather
than supplied as a potential or counting premise. -/
theorem p1218_cycleRemoteCharge_positivePair
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (data : M.proposition1218StageTwoCycleRemoteCharge U S steps T)
    (ready : ∀ a ∈ U.lower ∩ S, M.degreeIn S a ≠ 2) :
    1 ≤ data.preSingle.thirtyThreeACount := by
  classical
  have regionLower : data.region ⊆ U.lower ∩ S :=
    data.selection.region.subsetLarge.trans (p1218_componentHull_subset S (U.lower ∩ S) _)
  have regionState : data.region ⊆ S := regionLower.trans Finset.inter_subset_right
  have regionForest : M.IsForestIn hbond data.region :=
    M.opt1_isForestIn_of_subset hbond
      (regionLower.trans Finset.inter_subset_left) forest
  have noBottom : M.NoCBottomFixedEndIn S (U.lower ∩ S) :=
    p1218_nextAnchor_noBottom htop hbottom
      (p1218_nextAnchor_of_initialSelection data.selection)
  have degree : ∀ a ∈ data.region, M.degreeIn S a = 3 ∨ M.degreeIn S a = 4 := by
    intro a member
    have lower := M.opt1_two_le_degreeIn hpath hacyclic hreg htop hbottom
      (regionState member) (regionLower member) noBottom
    have notTwo := ready a (regionLower member)
    have upper := M.degreeIn_add_card_fixedPortsIn htop hbottom S a
    omega
  have two : (data.region.filter fun a => M.degreeIn S a = 3).card = 2 := by
    have same : (data.region.filter fun a => M.degreeIn S a = 3) =
        data.region ∩ M.proposition1218StageTwoDegreeThree S (U.lower ∩ S) := by
      ext a
      constructor
      · intro member
        obtain ⟨inside, three⟩ := Finset.mem_filter.mp member
        exact Finset.mem_inter.mpr ⟨inside,
          (p1218_mem_stageTwoDegreeThree S (U.lower ∩ S) a).mpr
            ⟨regionLower inside, three⟩⟩
      · intro member
        obtain ⟨inside, mark⟩ := Finset.mem_inter.mp member
        exact Finset.mem_filter.mpr ⟨inside,
          ((p1218_mem_stageTwoDegreeThree S (U.lower ∩ S) a).mp mark).2⟩
    rw [same]
    exact data.selection.region.twoMarks
  have initial := p1218_regionSigma_entry_le hbond
    data.selection.region.connected degree two
  change M.proposition1218StageTwoRegionSigma hbond S data.region ≤ -1 at initial
  by_contra notPositive
  have zero : data.preSingle.thirtyThreeACount = 0 := by omega
  have prefixReady : ∀ a ∈ (U.lower ∩ S) ∩ data.preSingle.start,
      M.degreeIn data.preSingle.start a ≠ 2 := by
    rw [data.prefixStart]
    intro a member
    exact ready a (Finset.mem_inter.mp member).1
  have three := p1218_regionRun_noPair_three hpath hacyclic hreg hnoTwo
    data.preSingle data.actions prefixReady zero
  have monotone := p1218_regionSigma_run_le hpath hreg hbond
    data.preSingle regionForest three
  have exhausted : data.region ∩ data.preSingle.remaining = ∅ := by
    rw [data.prefixEnd]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a member
    obtain ⟨inside, survives⟩ := Finset.mem_inter.mp member
    exact (Finset.mem_sdiff.mp survives).2
      (p1218_subset_goodClosure S (U.lower ∩ S) data.region inside)
  have initialCarrier : data.region ∩ data.preSingle.start = data.region := by
    rw [data.prefixStart]
    exact Finset.inter_eq_left.mpr regionState
  rw [exhausted, p1218_regionSigma_empty, initialCarrier, data.prefixStart] at monotone
  omega

/-- Positivity of the prefix gives positivity of the original full cycle,
using the existing decomposition with its unchanged suffix D. -/
theorem p1218_cycleRemoteCharge_fullCount_positive
    {U : M.proposition1217UD} {S T : Finset M.Atom}
    (R : M.proposition1217Run)
    (data : M.proposition1218StageTwoCycleRemoteCharge U S R.steps T)
    (positive : 1 ≤ data.preSingle.thirtyThreeACount) :
    1 ≤ R.thirtyThreeACount := by
  have counts := (p1218_cycleRemoteCharge_counts R data).2
  omega

/-- The original cycle records, original contact data and their positive
prefix counts are kept together on exactly the same chronological list. -/
inductive proposition1218StageTwoPositivePairTrace (M : RawIncidence)
    (U : M.proposition1217UD) :
    Finset M.Atom → List (Finset M.Atom × Finset M.Atom) → Finset M.Atom → Prop
  | nil {S : Finset M.Atom}
      (empty : M.proposition1218StageTwoLargeCarrier U.state U.lower ∩ S = ∅) :
      proposition1218StageTwoPositivePairTrace M U S [] S
  | cons {S next T : Finset M.Atom}
      {steps rest : List (Finset M.Atom × Finset M.Atom)}
      (cycle : M.proposition1218StageTwoRegionCycleTrace U S steps next)
      (data : M.proposition1218StageTwoCycleRemoteCharge U S steps next)
      (positive : 1 ≤ data.preSingle.thirtyThreeACount)
      (tail : proposition1218StageTwoPositivePairTrace M U next rest T) :
      proposition1218StageTwoPositivePairTrace M U S (steps ++ rest) T

/-- The existing remote trace is decorated with positive counts; neither
its choices nor its runs are reconstructed. -/
theorem p1218_remoteTrace_positivePair
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218StageTwoRemoteTrace U S steps T) :
    M.proposition1218StageTwoPositivePairTrace U S steps T := by
  induction trace with
  | nil empty => exact .nil empty
  | cons cycle data _ ih =>
      exact .cons cycle data
        (p1218_cycleRemoteCharge_positivePair hpath hacyclic hreg htop hbottom
          hnoTwo hbond forest data (p1218_regionCycle_ready cycle)) ih

/-- The same Stage 1 and original-H source execution now also carries a
positive actual pair count in every original selected-region prefix. All
earlier estimates, shapes, replay data and contact weights are retained. -/
theorem proposition1218_stageOne_exists_source_positive_pair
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
      M.proposition1218StageTwoPositivePairTrace V V.state Q.steps Q.remaining := by
  obtain ⟨R, V, Q, E, start, remaining, subset, upper, lower, canonical, noSeeds,
    four, full, good, statistics, qstart, qend, trace, cuts, keepUpper, noTop,
    noBottom, terminal, shapes, qfour, qpair, estart, esteps, eend, efour, epair,
    samePieces, legal, balance, ovBound, closure, remote⟩ :=
    proposition1218_stageOne_exists_source_remote_charge hpath hacyclic hreg htop hbottom
      hnoTwo U red small constants
  have positive := p1218_remoteTrace_positivePair hpath hacyclic hreg htop hbottom
    hnoTwo hbond canonical.1.2.1 remote
  exact ⟨R, V, Q, E, start, remaining, subset, upper, lower, canonical, noSeeds,
    four, full, good, statistics, qstart, qend, trace, cuts, keepUpper, noTop,
    noBottom, terminal, shapes, qfour, qpair, estart, esteps, eend, efour, epair,
    samePieces, legal, balance, ovBound, closure, remote, positive⟩

end Boltzmann.Molecule.RawIncidence

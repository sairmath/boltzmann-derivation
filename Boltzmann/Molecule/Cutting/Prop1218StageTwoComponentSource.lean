module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoComponentBudget

/-!
# The original source execution with the actual component balance

Every occurrence in the original census receives its entry no-single
condition from the preceding actual suffix, and its cut range from the
same original whole run. These produced conditions feed the component
balance theorem. The source producer is called once and retains every
original output, including the preceding numerical good-component bound.
No new execution or qualitative trace is constructed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A located original census cycle obtains both its natural source
context and its actual (13.10) balance. The caller locates the cycle;
entry no-single and cut confinement are inherited from the original trace. -/
theorem p1218_censusOccurrence_component_budget
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {S₀ T₀ : Finset M.Atom} {allSteps : List (Finset M.Atom × Finset M.Atom)}
    {trace : M.proposition1218StageTwoCensusTrace U S₀ allSteps T₀}
    {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    {cycle : M.proposition1218StageTwoRegionCycleTrace U S steps T}
    {data : M.proposition1218StageTwoCycleRemoteCharge U S steps T}
    (occurrence : M.proposition1218StageTwoCensusOccurrence U trace cycle data)
    (initial : M.proposition1218StageTwoNoSingleComponents S₀ (U.lower ∩ S₀)
      (M.proposition1218StageTwoLargeCarrier U.state U.lower))
    (cuts : ∀ sa ∈ allSteps,
      sa.2 ⊆ M.proposition1218StageTwoLargeCarrier U.state U.lower) :
    M.proposition1218StageTwoCycleOccurrenceContext U S steps T data ∧
      M.proposition1218StageTwoCycleComponentBudget U S steps T data := by
  have context := p1218_censusOccurrence_context occurrence initial cuts
  exact ⟨context, p1218_cycleRemoteCharge_component_budget hpath hacyclic hreg htop
    hbottom hnoTwo hbond forest hno data (p1218_regionCycle_ready cycle)
      context.entryNoSingle context.cutsH⟩

/-- Retain the original runs, data, census and all previous numerical
outputs. The added conclusion applies to every located cycle in that same
census, with no additional entry or confinement premise from the caller. -/
theorem proposition1218_stageOne_exists_source_component_budget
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
      M.proposition1218StageTwoCensusTrace V V.state Q.steps Q.remaining ∧
      (∀ {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)},
        M.proposition1218StageTwoRegionCycleTrace V S steps T →
        ∀ data : M.proposition1218StageTwoCycleRemoteCharge V S steps T,
          M.proposition1218StageTwoCycleLinearBound V S steps T data) ∧
      (∀ (trace : M.proposition1218StageTwoCensusTrace V V.state Q.steps Q.remaining)
        {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
        (cycle : M.proposition1218StageTwoRegionCycleTrace V S steps T)
        (data : M.proposition1218StageTwoCycleRemoteCharge V S steps T),
        M.proposition1218StageTwoCensusOccurrence V trace cycle data →
          M.proposition1218StageTwoCycleOccurrenceContext V S steps T data ∧
            M.proposition1218StageTwoCycleComponentBudget V S steps T data) := by
  obtain ⟨R, V, Q, E, start, remaining, subset, upper, lower, canonical, noSeeds,
    four, full, good, statistics, qstart, qend, trace, cuts, keepUpper, noTop,
    noBottom, terminal, shapes, qfour, qpair, estart, esteps, eend, efour, epair,
    samePieces, legal, balance, ovBound, closure, remote, positive, census, numerical⟩ :=
    proposition1218_stageOne_exists_source_linear_budget hpath hacyclic hreg htop hbottom
      hnoTwo U red small constants
  have initial : M.proposition1218StageTwoNoSingleComponents V.state (V.lower ∩ V.state)
      (M.proposition1218StageTwoLargeCarrier V.state V.lower) := by
    simpa only [Finset.inter_eq_left.mpr (proposition1217_lower_subset_state V)] using
      p1218_largeCarrier_initial_noSingle V
  have components : ∀
      (trace : M.proposition1218StageTwoCensusTrace V V.state Q.steps Q.remaining)
      {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
      (cycle : M.proposition1218StageTwoRegionCycleTrace V S steps T)
      (data : M.proposition1218StageTwoCycleRemoteCharge V S steps T),
      M.proposition1218StageTwoCensusOccurrence V trace cycle data →
        M.proposition1218StageTwoCycleOccurrenceContext V S steps T data ∧
          M.proposition1218StageTwoCycleComponentBudget V S steps T data := by
    intro trace S T steps cycle data occurrence
    exact p1218_censusOccurrence_component_budget hpath hacyclic hreg htop hbottom
      hnoTwo hbond canonical.1.2.1 canonical.1.2.2.2.2 occurrence initial cuts
  exact ⟨R, V, Q, E, start, remaining, subset, upper, lower, canonical, noSeeds,
    four, full, good, statistics, qstart, qend, trace, cuts, keepUpper, noTop,
    noBottom, terminal, shapes, qfour, qpair, estart, esteps, eend, efour, epair,
    samePieces, legal, balance, ovBound, closure, remote, positive, census, numerical, components⟩

end Boltzmann.Molecule.RawIncidence

module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoLinearBudget

/-!
# The original source execution with the numerical good-component bound

The existing census producer is called once. Its original runs, regions,
contacts, component replay and mark balance are retained, and every actual
cycle with its existing contact data satisfies the numerical bound (13.9).
The conclusion applies directly to the data stored in the same census
trace. It constructs no new run, region choice or qualitative trace.

The good-component count keeps the existing restricted seed convention.
Post-cycle component and potential estimates are not asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Numerical conclusions indexed by the original cycle and contact data.
The real bound is the literal arithmetic expression from (13.9), and the
integer bound avoids truncated subtraction and integer division. -/
structure proposition1218StageTwoCycleLinearBound (M : RawIncidence)
    (U : M.proposition1217UD) (S : Finset M.Atom)
    (steps : List (Finset M.Atom × Finset M.Atom)) (T : Finset M.Atom)
    (data : M.proposition1218StageTwoCycleRemoteCharge U S steps T) : Prop where
  prefixPositive : 1 ≤ data.preSingle.thirtyThreeACount
  prefixLinear :
    (M.proposition1218StageTwoGoodComponents S (U.lower ∩ S) data.region).card ≤
      2 * data.preSingle.thirtyThreeACount + 4
  prefixPaper :
    max (1 : ℝ)
      ((((M.proposition1218StageTwoGoodComponents S (U.lower ∩ S) data.region).card : ℝ)
        - 2) / 2 - 2) ≤ (data.preSingle.thirtyThreeACount : ℝ)
  prefixInteger :
    max (2 : ℤ)
      (((M.proposition1218StageTwoGoodComponents S (U.lower ∩ S) data.region).card : ℤ)
        - 6) ≤ 2 * (data.preSingle.thirtyThreeACount : ℤ)
  cyclePaper :
    max (1 : ℝ)
      ((((M.proposition1218StageTwoGoodComponents S (U.lower ∩ S) data.region).card : ℝ)
        - 2) / 2 - 2) ≤
      ((steps.countP fun sa => decide (M.PieceIsThirtyThreeA sa.1 sa.2)) : ℝ)

/-- The same actual cycle supplies entry readiness. All numerical bounds
are derived from its source geometry and already stored contact data. -/
theorem p1218_regionCycle_linear_budget
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (cycle : M.proposition1218StageTwoRegionCycleTrace U S steps T)
    (data : M.proposition1218StageTwoCycleRemoteCharge U S steps T) :
    M.proposition1218StageTwoCycleLinearBound U S steps T data := by
  have ready := p1218_regionCycle_ready cycle
  exact ⟨p1218_cycleRemoteCharge_positivePair hpath hacyclic hreg htop hbottom hnoTwo
      hbond forest data ready,
    p1218_cycleRemoteCharge_linear_bound hpath hacyclic hreg htop hbottom hnoTwo
      hbond forest hno data ready,
    p1218_cycleRemoteCharge_paper_bound hpath hacyclic hreg htop hbottom hnoTwo
      hbond forest hno data ready,
    p1218_cycleRemoteCharge_integer_bound hpath hacyclic hreg htop hbottom hnoTwo
      hbond forest hno data ready,
    p1218_cycleRemoteCharge_steps_paper_bound hpath hacyclic hreg htop hbottom hnoTwo
      hbond forest hno data ready⟩

/-- One call to the original census producer retains all original outputs
and supplies numerical bounds for its unchanged cycle data. The universal
conclusion can be instantiated at each constructor of that census trace. -/
theorem proposition1218_stageOne_exists_source_linear_budget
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
          M.proposition1218StageTwoCycleLinearBound V S steps T data) := by
  obtain ⟨R, V, Q, E, start, remaining, subset, upper, lower, canonical, noSeeds,
    four, full, good, statistics, qstart, qend, trace, cuts, keepUpper, noTop,
    noBottom, terminal, shapes, qfour, qpair, estart, esteps, eend, efour, epair,
    samePieces, legal, balance, ovBound, closure, remote, positive, census⟩ :=
    proposition1218_stageOne_exists_source_cycle_census hpath hacyclic hreg htop hbottom
      hnoTwo U red small constants
  have numerical : ∀ {S T : Finset M.Atom}
      {steps : List (Finset M.Atom × Finset M.Atom)},
      M.proposition1218StageTwoRegionCycleTrace V S steps T →
      ∀ data : M.proposition1218StageTwoCycleRemoteCharge V S steps T,
        M.proposition1218StageTwoCycleLinearBound V S steps T data := by
    intro S T steps cycle data
    exact p1218_regionCycle_linear_budget hpath hacyclic hreg htop hbottom hnoTwo hbond
      canonical.1.2.1 canonical.1.2.2.2.2 cycle data
  exact ⟨R, V, Q, E, start, remaining, subset, upper, lower, canonical, noSeeds,
    four, full, good, statistics, qstart, qend, trace, cuts, keepUpper, noTop,
    noBottom, terminal, shapes, qfour, qpair, estart, esteps, eend, efour, epair,
    samePieces, legal, balance, ovBound, closure, remote, positive, census, numerical⟩

end Boltzmann.Molecule.RawIncidence

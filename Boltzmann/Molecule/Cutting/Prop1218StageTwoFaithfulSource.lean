module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoLargeGainSource

/-!
# A single source execution retaining the Stage 1 singleton evidence

Call the Stage 1 source once and retain its actual run R, output V and
singleton evidence. Execute the original large-carrier phase once on that
same V. All subsequent constructions decorate its own trace or prove
estimates about its own endpoints; none performs another Stage 1 or phase.

This reproduces every large-gain source conclusion on the new jointly
produced R/V/Q/E while retaining the singleton evidence needed when the
initial run is prepended to a complete cutting. It does not identify this
existential witness with a separately produced witness, and does not
assert the Reduction 1 goodness convention from a piece shape alone.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Produce the original runs jointly, with every earlier trace and estimate
and the same Stage 1 run's singleton evidence. -/
theorem proposition1218_stageOne_exists_source_faithful_gain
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
            M.proposition1218StageTwoCycleComponentBudget V S steps T data) ∧
      (∀ (trace : M.proposition1218StageTwoCensusTrace V V.state Q.steps Q.remaining)
        {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
        (cycle : M.proposition1218StageTwoRegionCycleTrace V S steps T)
        (data : M.proposition1218StageTwoCycleRemoteCharge V S steps T),
        M.proposition1218StageTwoCensusOccurrence V trace cycle data →
          M.proposition1218StageTwoCyclePotentialBudget V S steps T data) ∧
      M.proposition1218StageTwoPotential V.state V.lower -
        M.proposition1218StageTwoPotential Q.remaining (V.lower ∩ Q.remaining) ≤
          (Q.thirtyThreeACount : ℝ) ∧
      (M.proposition1218OvComponentNumber V.state
        (M.proposition1218StageTwoZ0 V.state V.lower) : ℝ) / 10 ≤
          (Q.thirtyThreeACount : ℝ) ∧
      (∀ sa ∈ R.steps, ∃ n : M.Atom, sa.2 = {n}) := by
  obtain ⟨R, V, start, remaining, subset, upper, lower, canonical, noSeeds,
    four, full, good, singletons, _⟩ :=
    proposition1218_stageOne_exists_source_bound hpath hacyclic hreg htop hbottom
      hnoTwo U red small constants
  obtain ⟨Q, qstart, qend, trace, cuts, noBottom, terminal, shapes, qfour, qpair,
    balance, ovBound⟩ := proposition1218_stageTwo_large_exists_boundary_marks
      hpath hacyclic hreg htop hbottom hnoTwo V canonical.1.2.1
      canonical.1.2.2.2.2 canonical.2.2 canonical.1.2.2.2.1
  have lowerCuts : ∀ sa ∈ Q.steps, sa.2 ⊆ V.lower :=
    fun sa entry => (cuts sa entry).trans (p1218_componentHull_subset V.state V.lower _)
  have keepUpper := p1218_lowerRun_upper_preserved hpath canonical.1.2.2.2.2
    canonical.2.1 Q qstart lowerCuts
  have compatible : Q.start = R.remaining := qstart.trans remaining.symm
  let E := R.appendRun Q compatible
  have closure := p1218_largeTrace_exact_closure hpath hacyclic hreg htop hbottom
    hnoTwo hbond canonical.1.2.1 canonical.1.2.2.2.2 trace
  have remote := p1218_largeTrace_remote_charge hpath hacyclic hreg htop hbottom
    hnoTwo hbond canonical.1.2.1 canonical.1.2.2.2.2 trace
  have positive := p1218_remoteTrace_positivePair hpath hacyclic hreg htop hbottom
    hnoTwo hbond canonical.1.2.1 remote
  have census := p1218_positivePairTrace_census hpath hacyclic hreg hnoTwo hbond
    canonical.1.2.1 canonical.1.2.2.2.2 positive
  have initial : M.proposition1218StageTwoNoSingleComponents V.state (V.lower ∩ V.state)
      (M.proposition1218StageTwoLargeCarrier V.state V.lower) := by
    simpa only [Finset.inter_eq_left.mpr (proposition1217_lower_subset_state V)] using
      p1218_largeCarrier_initial_noSingle V
  have phase := p1218_censusTrace_potential_bound hpath hacyclic hreg htop hbottom
    hnoTwo hbond canonical.1.2.1 canonical.1.2.2.2.2 census initial cuts
  have phaseBound : M.proposition1218StageTwoPotential V.state V.lower -
      M.proposition1218StageTwoPotential Q.remaining (V.lower ∩ Q.remaining) ≤
        (Q.thirtyThreeACount : ℝ) := by
    simpa only [Finset.inter_eq_left.mpr (proposition1217_lower_subset_state V),
      proposition1217Run.thirtyThreeACount] using phase
  have gain : (M.proposition1218OvComponentNumber V.state
      (M.proposition1218StageTwoZ0 V.state V.lower) : ℝ) / 10 ≤
      (Q.thirtyThreeACount : ℝ) := by
    apply le_trans ?_ phaseBound
    simpa only [qend] using
      (p1218_largeCarrier_potential_gain hpath canonical.1.2.2.2.2)
  refine ⟨R, V, Q, E, start, remaining, subset, upper, lower, canonical, noSeeds,
    four, full, good, ?_, qstart, qend, trace, cuts, keepUpper.1, keepUpper.2,
    noBottom, terminal, shapes, qfour, qpair, start, rfl,
    R.appendRun_remaining Q compatible, ?_, R.appendRun_thirtyThreeACount Q compatible,
    Q.lowerReplay_samePieces V.lower, Q.lowerReplay_legal V.lower lowerCuts,
    balance, ovBound, closure, remote, positive, census, ?_, ?_, ?_,
    phaseBound, gain, singletons⟩
  · intro Y hY
    exact proposition1218_stageTwo_seedStatistics hpath hacyclic hreg htop hbottom canonical hY
  · change (R.appendRun Q compatible).fourCount = R.fourCount
    rw [proposition1217Run.appendRun_fourCount, qfour, Nat.add_zero]
  · intro S T steps cycle data
    exact p1218_regionCycle_linear_budget hpath hacyclic hreg htop hbottom
      hnoTwo hbond canonical.1.2.1 canonical.1.2.2.2.2 cycle data
  · intro census S T steps cycle data occurrence
    exact p1218_censusOccurrence_component_budget hpath hacyclic hreg htop hbottom
      hnoTwo hbond canonical.1.2.1 canonical.1.2.2.2.2 occurrence initial cuts
  · intro census S T steps cycle data occurrence
    exact (p1218_censusOccurrence_potential_budget hpath hacyclic hreg htop hbottom
      hnoTwo hbond canonical.1.2.1 canonical.1.2.2.2.2 occurrence initial cuts).2.2

end Boltzmann.Molecule.RawIncidence

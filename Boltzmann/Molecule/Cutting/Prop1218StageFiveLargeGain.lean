module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveLargeSource
public import Boltzmann.Molecule.Cutting.Prop1218StageFiveLargePotential

/-!
# Original Stage 5 source produces the actual fixed-hull μ/10 gain

Call the source execution producer once, retaining the exact cleanup R,
fixed carrier H, actual large-loop Q and literal concatenation E. Its
original marked-component lower bound and the telescoped bounds of those
same cycles sandwich the potential drop. This proves the μ/10 gain for
the actual 33A count of Q and E. Forest is ordinary source geometry.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Original source assumptions construct the fixed-hull execution and its
actual μ/10 pair gain, retaining all original carrier and run identities. -/
theorem p1218_stageFive_upper_cleanup_large_gain
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwoSegments : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (hbond : M.BondOrientationWellFormed)
    (U : M.proposition1217UD) (forest : M.IsForestIn hbond U.upper)
    (originalNoTwo : ∀ a ∈ U.upper, M.degreeIn U.state a ≠ 2)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noTop : M.NoCTopFixedEndIn U.state U.upper)
    (noSingleton : ∀ B ⊆ U.upper, M.r106IsFullIn Finset.univ B → ∀ e : M.BondEdge,
      M.udIntactBondsBetween hbond Finset.univ B (Finset.univ \ B) ≠ {e})
    (noIsolated : ∀ B ⊆ U.upper, B.Nonempty →
      M.udIntactBondsBetween hbond Finset.univ B (Finset.univ \ B) ≠ ∅) :
    ∃ (cuts : List M.Atom) (R : M.proposition1217Run),
      M.Section15MaintrDegreeTwoRun U.upper U.upper cuts R.remaining ∧
      cuts.Nodup ∧ R.start = U.state \ U.lower ∧ R.remaining = U.upper \ cuts.toFinset ∧
      R.steps = M.proposition1218DegreeTwoSteps U.upper cuts ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2) ∧ R.fourCount = 0 ∧
      M.NoCTopFixedEndIn R.remaining R.remaining ∧
      (∀ a ∈ R.remaining, M.degreeIn R.remaining a ≠ 2) ∧
      M.proposition1218MainudX0 U = cuts.toFinset.filter (fun a => M.atomKind a = .C) ∧
      M.proposition1218MainudX1 U = R.remaining.filter
        (fun a => M.atomKind a = .C ∧ M.degreeIn R.remaining a = 3) ∧
      M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U) ≤
        M.proposition1218OvComponentNumber R.remaining
          (R.remaining.filter (fun a => M.degreeIn R.remaining a = 3)) ∧
      M.proposition1218MainudX1 U ⊆ M.proposition1218StageTwoZ0 R.remaining R.remaining ∧
      let H := M.proposition1218StageFiveCarrier U R.remaining
      M.proposition1218MainudX1 U ⊆ H ∧ H ⊆ R.remaining ∧
      (∀ p : M.Port, M.portAtom p ∈ H → M.portForm H p = M.portForm R.remaining p) ∧
      (∀ a ∈ H, M.degreeIn H a = M.degreeIn R.remaining a) ∧
      M.NoCTopFixedEndIn H H ∧ (∀ a ∈ H, M.degreeIn H a ≠ 2) ∧
      (∀ a ∈ H, M.proposition1218StageTwoLowerComponent H H a =
        M.proposition1218StageTwoLowerComponent R.remaining R.remaining a) ∧
      (∀ a ∈ H, 2 ≤ (M.proposition1218StageTwoLowerComponent H H a ∩
        M.proposition1218StageTwoDegreeThree H H).card) ∧
      M.proposition1218StageTwoDegreeThree H H = M.proposition1218MainudX1 U ∪
        H.filter (fun a => M.atomKind a = .O ∧ M.degreeIn H a = 3) ∧
      M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U) ≤
        M.proposition1218OvComponentNumber H (M.proposition1218StageTwoDegreeThree H H) ∧
      ∃ Q E : M.proposition1217Run,
        Q.start = R.remaining ∧ Q.remaining = R.remaining \ H ∧
        M.proposition1218StageFiveLargeTrace R.remaining H R.remaining Q.steps Q.remaining ∧
        (∀ sa ∈ Q.steps, sa.2 ⊆ H) ∧
        M.NoCTopFixedEndIn Q.remaining Q.remaining ∧
        (∀ a ∈ Q.remaining, M.degreeIn Q.remaining a ≠ 2) ∧
        (∀ sa ∈ Q.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
          M.PieceIsThirtyThreeA sa.1 sa.2) ∧ Q.fourCount = 0 ∧
        Q.thirtyThreeACount = Q.steps.countP (fun sa => decide (sa.2.card = 2)) ∧
        E.start = R.start ∧ E.steps = R.steps ++ Q.steps ∧ E.remaining = Q.remaining ∧
        E.fourCount = 0 ∧ E.thirtyThreeACount = R.thirtyThreeACount + Q.thirtyThreeACount ∧
        (M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U) : ℝ) / 10 ≤
          M.proposition1218StageTwoPotential R.remaining R.remaining -
            M.proposition1218StageTwoPotential Q.remaining Q.remaining ∧
        M.proposition1218StageTwoPotential R.remaining R.remaining -
          M.proposition1218StageTwoPotential Q.remaining Q.remaining ≤
            (Q.thirtyThreeACount : ℝ) ∧
        (M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U) : ℝ) / 10 ≤
          (Q.thirtyThreeACount : ℝ) ∧
        E.thirtyThreeACount = Q.thirtyThreeACount ∧
        (M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U) : ℝ) / 10 ≤
          (E.thirtyThreeACount : ℝ) := by
  classical
  obtain ⟨cuts, R, trace, nodup, start, remaining, steps, shapes, four, noTopFinal,
    terminal, x0, x1, components, seeds, selected, inside, ports, degrees,
    noTopH, noTwoH, componentEq, twoMarks, marked, count, Q, E, qStart, qEnd,
    qTrace, qCuts, qNoTop, qTerminal, qShapes, qFour, qCount, eStart, eSteps,
    eEnd, eFour, eCount, lowerBound⟩ :=
      p1218_stageFive_upper_cleanup_large_run path acyclic regular noTwoSegments
        top bottom hbond U originalNoTwo noReverse noTop noSingleton noIsolated
  have remainingSubset : R.remaining ⊆ U.upper := by
    rw [remaining]
    exact Finset.sdiff_subset
  have remainingForest := M.opt1_isForestIn_of_subset hbond remainingSubset forest
  have potentialBound := p1218_stageFive_largeTrace_potential_bound path acyclic regular
    top bottom noTwoSegments hbond remainingForest qTrace noTopFinal terminal
    (p1218_stageFive_hull_initial_noSingle seeds)
  have qGain : (M.proposition1218OvComponentNumber U.state
      (M.proposition1218MainudX1 U) : ℝ) / 10 ≤ (Q.thirtyThreeACount : ℝ) :=
    lowerBound.trans potentialBound
  have eExact : E.thirtyThreeACount = Q.thirtyThreeACount := by
    rw [eCount, p1218_run_thirtyThreeACount_eq_zero_of_two R shapes, Nat.zero_add]
  refine ⟨cuts, R, trace, nodup, start, remaining, steps, shapes, four, noTopFinal,
    terminal, x0, x1, components, seeds, selected, inside, ports, degrees, noTopH,
    noTwoH, componentEq, twoMarks, marked, count, Q, E, qStart, qEnd, qTrace, qCuts,
    qNoTop, qTerminal, qShapes, qFour, qCount, eStart, eSteps, eEnd, eFour, eCount,
    lowerBound, potentialBound, qGain, eExact, ?_⟩
  rw [eExact]
  exact qGain

end Boltzmann.Molecule.RawIncidence

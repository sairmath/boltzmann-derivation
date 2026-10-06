module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveLargeLoop
public import Boltzmann.Molecule.Cutting.Prop1218StageFiveHullPotential

/-!
# The same Stage 5 source cleanup followed by the complete fixed-H loop

The source carrier producer is called once. Its exact R, X0/X1 identities,
selected whole-component hull and component counts are retained. The seed
property produces the full actual upper loop Q, which is appended to that
same R as E. Its endpoint is the actual complement of H; no carrier
restriction is passed off as an executed cut, and no gain is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Original Stage 5 source data constructs the full actual selected-hull
execution and exact original counters while retaining every carrier fact. -/
theorem p1218_stageFive_upper_cleanup_large_run
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwoSegments : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (hbond : M.BondOrientationWellFormed)
    (U : M.proposition1217UD)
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
            M.proposition1218StageTwoPotential Q.remaining Q.remaining := by
  classical
  obtain ⟨cuts, R, trace, nodup, start, remaining, steps, shapes, four, noTopFinal,
    terminal, x0, x1, components, seeds, selected, inside, ports, degrees,
    noTopH, noTwoH, componentEq, twoMarks, marked, count⟩ :=
      p1218_stageFive_upper_cleanup_carrier path acyclic regular top bottom hbond U
        originalNoTwo noReverse noTop noSingleton noIsolated
  obtain ⟨Q, qStart, qEnd, qTrace, qCuts, qNoTop, qTerminal, qShapes, qFour, qCount⟩ :=
    proposition1218_stageFive_large_initial_exists path acyclic regular top bottom noTwoSegments
      R.remaining (M.proposition1218MainudX1 U) seeds noTopFinal terminal
  let E := R.appendRun Q qStart
  refine ⟨cuts, R, trace, nodup, start, remaining, steps, shapes, four, noTopFinal,
    terminal, x0, x1, components, seeds, selected, inside, ports, degrees, noTopH,
    noTwoH, componentEq, twoMarks, marked, count, Q, E, qStart, qEnd, qTrace, qCuts,
    qNoTop, qTerminal, qShapes, qFour, qCount, rfl, rfl, R.appendRun_remaining Q qStart,
    ?_, R.appendRun_thirtyThreeACount Q qStart, ?_⟩
  · change (R.appendRun Q qStart).fourCount = 0
    rw [proposition1217Run.appendRun_fourCount, four, qFour, Nat.zero_add]
  · have marked : (M.proposition1218OvComponentNumber U.state
        (M.proposition1218MainudX1 U) : ℝ) ≤
        (M.proposition1218OvComponentNumber
          (M.proposition1218StageFiveCarrier U R.remaining)
          (M.proposition1218StageTwoDegreeThree
            (M.proposition1218StageFiveCarrier U R.remaining)
            (M.proposition1218StageFiveCarrier U R.remaining)) : ℝ) := by
      exact_mod_cast count
    have drop := p1218_stageFive_hull_potential_drop path R.remaining
      (M.proposition1218MainudX1 U)
    dsimp only at drop
    unfold proposition1218StageFiveCarrier at marked
    rw [qEnd]
    linarith

end Boltzmann.Molecule.RawIncidence

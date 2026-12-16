module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveSelection

/-!
# A source-generated Stage 5 region in the unchanged whole remaining state

The carrier producer is called once. The first region is chosen using
surviving bonds and degrees in that same Run's remaining state, before
any other component is discarded. It is contained in the selected union
and closed under all current children in the whole remaining state.
This selects the actual first region; it does not assert an executed
3COMPUP cutting sequence or its gain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Every selected component of the source-generated Stage 5 Run supplies
an allowed two-mark, child-closed region in the same whole current state.
All preceding witnesses, classifications and carrier conclusions are retained. -/
theorem p1218_stageFive_upper_cleanup_select
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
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
      (∀ a ∈ H, ∃ A : Finset M.Atom,
        A ⊆ H ∧ A ⊆ M.proposition1218StageTwoLowerComponent R.remaining R.remaining a ∧
        (∀ x y : M.AtomIn A, M.PostCutSameComponentWithin R.remaining A x y) ∧
        (∀ x ∈ A, ∀ y ∈ R.remaining,
          M.proposition1218LiveParent R.remaining x y → y ∈ A) ∧
        (A ∩ M.proposition1218StageTwoDegreeThree R.remaining R.remaining).card = 2) := by
  classical
  obtain ⟨cuts, R, trace, nodup, start, remaining, steps, shapes, four, noTopFinal,
    terminal, x0, x1, components, seeds, selected, inside, ports, degrees,
    noTopH, noTwoH, componentEq, twoMarks, marked, count⟩ :=
      p1218_stageFive_upper_cleanup_carrier path acyclic regular top bottom hbond U
        originalNoTwo noReverse noTop noSingleton noIsolated
  refine ⟨cuts, R, trace, nodup, start, remaining, steps, shapes, four, noTopFinal,
    terminal, x0, x1, components, seeds, selected, inside, ports, degrees,
    noTopH, noTwoH, componentEq, twoMarks, marked, count, ?_⟩
  intro a member
  have oldMarks : 2 ≤ (M.proposition1218StageTwoLowerComponent R.remaining R.remaining a ∩
      M.proposition1218StageTwoDegreeThree R.remaining R.remaining).card := by
    obtain ⟨b, seed, inComponent⟩ := Finset.mem_biUnion.mp member
    rw [p1218_lowerComponent_eq_of_mem inComponent]
    exact (Finset.mem_filter.mp (seeds seed)).2
  obtain ⟨A, inComponent, connected, closed, marks⟩ :=
    p1218_stageFive_component_select path acyclic regular top bottom noTopFinal
      (inside member) oldMarks
  exact ⟨A, inComponent.trans (p1218_lowerComponent_subset_componentHull member),
    inComponent, connected, closed, marks⟩

end Boltzmann.Molecule.RawIncidence

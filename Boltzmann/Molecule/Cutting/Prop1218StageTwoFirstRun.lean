module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoFirstMono

/-!
# Recording the first selected lower cut in the original run

The first source branch cuts either its anchor or its anchor and a lower
three-degree ov-neighbour. This file records that actual whole-state cut as
one step of `proposition1217Run`, with zero Four count and the exact 33A
indicator. It appends that step to the same Stage 1 run and preserves the
Stage 1 statistics on its original remainder.

Only the first cut is produced. Its local MONO property uses the surviving
part of the original live focus. No cleanup, complete restricted sweep,
canonical remainder, or positive 3COMPDN gain is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

/-- The number of actual recorded steps of a partial run whose piece is 33A. -/
noncomputable def proposition1217Run.thirtyThreeACount (R : M.proposition1217Run) :
    ℕ := by
  classical
  exact R.steps.countP fun sa => decide (M.PieceIsThirtyThreeA sa.1 sa.2)

/-- The 33A count is additive on the original concatenated step lists. -/
theorem proposition1217Run.appendRun_thirtyThreeACount
    (R Q : M.proposition1217Run) (middle : Q.start = R.remaining) :
    (R.appendRun Q middle).thirtyThreeACount =
      R.thirtyThreeACount + Q.thirtyThreeACount := by
  show List.countP _ (R.steps ++ Q.steps) = _
  exact List.countP_append

/-- The first partner may leave A, but the cut remains inside the selected
whole-component large carrier. No free detachment is performed. -/
theorem p1218_firstCut_subset_large
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {A B : Finset M.Atom} {n : M.Atom}
    (selection : M.proposition1218StageTwoInitialSelection U A n)
    (cut : M.proposition1218StageTwoFirstCut U n B) :
    B ⊆ M.proposition1218StageTwoLargeCarrier U.state U.lower := by
  classical
  have hn := selection.region.subsetLarge selection.anchor_mem
  cases cut with
  | singleton _ => exact Finset.singleton_subset_iff.mpr hn
  | pair hk _ _ hov =>
      exact Finset.insert_subset_iff.mpr ⟨hn, Finset.singleton_subset_iff.mpr
        (p1218_initial_neighbour_mem_large hpath hno selection hk hov)⟩

/-- The actual first cut gives an original one-step elementary run, its
exact counters, and local MONO on the same whole-state remainder. -/
theorem proposition1218_stageTwo_firstCut_run
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    {A B : Finset M.Atom} {n : M.Atom}
    (selection : M.proposition1218StageTwoInitialSelection U A n)
    (cut : M.proposition1218StageTwoFirstCut U n B) :
    ∃ Q : M.proposition1217Run,
      Q.start = U.state ∧ Q.steps = [(U.state, B)] ∧
      Q.remaining = U.state \ B ∧ Q.fourCount = 0 ∧
      Q.thirtyThreeACount =
        (if M.proposition1218StageTwoHasThreeNeighbour U n then 1 else 0) ∧
      B ⊆ M.proposition1218StageTwoLargeCarrier U.state U.lower ∧
      M.NoCTopFixedEndIn Q.remaining
        (M.proposition1218StageTwoLiveFocus U.state U.lower n \ B) ∧
      M.NoCBottomFixedEndIn Q.remaining
        ((U.lower \ B) \ (M.proposition1218StageTwoLiveFocus U.state U.lower n \ B)) := by
  classical
  have hn := (Finset.mem_filter.mp selection.anchor_focus).1
  have subset : B ⊆ U.state := fun a ha => proposition1217_lower_subset_state U
    (p1218_firstCut_subset_lower cut hn ha)
  have elementary := p1218_firstCut_elementary hpath hacyclic hreg hnoTwo
    canonical.2.2 hn selection.anchor_degree cut
  let Q : M.proposition1217Run := {
    start := U.state
    steps := [(U.state, B)]
    piece_subset := by
      intro sa hsa
      have equal : sa = (U.state, B) := by simpa only [List.mem_singleton] using hsa
      simpa only [equal] using subset
    elementary := by
      intro sa hsa
      have equal : sa = (U.state, B) := by simpa only [List.mem_singleton] using hsa
      simpa only [equal] using elementary
    chain := by simp
    head := by simp }
  have remaining : Q.remaining = U.state \ B := rfl
  have notFour := (p1218_firstCut_noExceptional hpath hacyclic hreg hnoTwo
    canonical.2.2 hn selection.anchor_degree cut).1
  have pairIff := p1218_firstCut_pieceIsThirtyThreeA_iff hpath hacyclic hreg hnoTwo
    canonical.2.2 hn selection.anchor_degree cut
  refine ⟨Q, rfl, rfl, remaining, ?_, ?_,
    p1218_firstCut_subset_large hpath canonical.1.2.2.2.2 selection cut, ?_⟩
  · simp [proposition1217Run.fourCount, Q, notFour]
  · simp [proposition1217Run.thirtyThreeACount, Q, pairIff]
  · rw [remaining]
    exact proposition1218_stageTwo_firstCut_mono hpath hacyclic hreg htop hbottom
      canonical selection cut

/-- Append the first cut to an actual prefix ending at U, retaining the
literal original step list and adding its exact 33A indicator. -/
theorem proposition1218_stageTwo_firstCut_append
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    {A B : Finset M.Atom} {n : M.Atom}
    (selection : M.proposition1218StageTwoInitialSelection U A n)
    (cut : M.proposition1218StageTwoFirstCut U n B)
    (R : M.proposition1217Run) (middle : R.remaining = U.state) :
    ∃ P : M.proposition1217Run,
      P.start = R.start ∧ P.steps = R.steps ++ [(U.state, B)] ∧
      P.remaining = U.state \ B ∧ P.fourCount = R.fourCount ∧
      P.thirtyThreeACount = R.thirtyThreeACount +
        (if M.proposition1218StageTwoHasThreeNeighbour U n then 1 else 0) ∧
      B ⊆ M.proposition1218StageTwoLargeCarrier U.state U.lower ∧
      M.NoCTopFixedEndIn P.remaining
        (M.proposition1218StageTwoLiveFocus U.state U.lower n \ B) ∧
      M.NoCBottomFixedEndIn P.remaining
        ((U.lower \ B) \ (M.proposition1218StageTwoLiveFocus U.state U.lower n \ B)) := by
  obtain ⟨Q, start, steps, remaining, four, pair, large, mono⟩ :=
    proposition1218_stageTwo_firstCut_run hpath hacyclic hreg htop hbottom hnoTwo
      canonical selection cut
  have compatible : Q.start = R.remaining := start.trans middle.symm
  refine ⟨R.appendRun Q compatible, rfl, ?_, ?_, ?_, ?_, large, ?_⟩
  · change R.steps ++ Q.steps = _
    rw [steps]
  · rw [proposition1217Run.appendRun_remaining, remaining]
  · rw [proposition1217Run.appendRun_fourCount, four, Nat.add_zero]
  · rw [proposition1217Run.appendRun_thirtyThreeACount, pair]
  · rw [proposition1217Run.appendRun_remaining]
    exact mono

/-- One Stage 1 R,V produces the source region, anchor, actual first cut,
and extended original run whenever its Z0 is nonempty. All Stage 1
statistics still refer to that same V; the new remainder has local MONO. -/
theorem proposition1218_stageOne_exists_source_first_cut
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    {rho3 cTwo cFive : ℝ} (red : M.proposition1217ReductionTwo hbond U rho3 cFive)
    (small : ((M.proposition1218SourceUpperTwoConnections U).card : ℝ) ≤ cTwo⁻¹ * rho3)
    (constants : 2 * cTwo⁻¹ * rho3 ≤ rho3 / 20) :
    ∃ (R : M.proposition1217Run) (V : M.proposition1217UD),
      R.start = U.state ∧ R.remaining = V.state ∧ V.state ⊆ U.state ∧
      V.upper = U.upper ∩ V.state ∧ V.lower = U.lower ∩ V.state ∧
      M.proposition1217IsCanonicalUD hbond V ∧
      M.proposition1218SourceUpperTwoConnections V = ∅ ∧
      (R.fourCount : ℝ) ≤ cTwo⁻¹ * rho3 ∧
      (M.proposition1217FullComponentNumber V : ℝ) ≤ 10 * cFive⁻¹ * rho3 ∧
      rho3 / 5 ≤ ((M.proposition1218GoodUDConnections V).card : ℝ) ∧
      (∀ Y : Finset M.Atom, Y ⊆ V.lower → M.proposition1218StageTwoSeedStatistics V Y) ∧
      ((M.proposition1218StageTwoZ0 V.state V.lower).Nonempty →
        ∃ (A : Finset M.Atom) (n : M.Atom) (B : Finset M.Atom) (P : M.proposition1217Run),
          M.proposition1218StageTwoInitialSelection V A n ∧
          M.proposition1218StageTwoFirstCut V n B ∧
          P.start = U.state ∧ P.steps = R.steps ++ [(V.state, B)] ∧
          P.remaining = V.state \ B ∧ P.fourCount = R.fourCount ∧
          P.thirtyThreeACount = R.thirtyThreeACount +
            (if M.proposition1218StageTwoHasThreeNeighbour V n then 1 else 0) ∧
          B ⊆ M.proposition1218StageTwoLargeCarrier V.state V.lower ∧
          M.NoCTopFixedEndIn P.remaining
            (M.proposition1218StageTwoLiveFocus V.state V.lower n \ B) ∧
          M.NoCBottomFixedEndIn P.remaining
            ((V.lower \ B) \ (M.proposition1218StageTwoLiveFocus V.state V.lower n \ B))) := by
  obtain ⟨R, V, start, remaining, subset, upper, lower, canonical, noSeeds,
    four, full, good, statistics, select⟩ :=
    proposition1218_stageOne_exists_source_two_mark_selection hpath hacyclic hreg htop hbottom
      hnoTwo U red small constants
  refine ⟨R, V, start, remaining, subset, upper, lower, canonical, noSeeds,
    four, full, good, statistics, ?_⟩
  intro nonempty
  obtain ⟨A, n, selection⟩ := select nonempty
  obtain ⟨B, cut⟩ := p1218_firstCut_exists V n
  obtain ⟨P, pstart, psteps, prest, pfour, ppair, large, mono⟩ :=
    proposition1218_stageTwo_firstCut_append hpath hacyclic hreg htop hbottom hnoTwo
      canonical selection cut R remaining
  exact ⟨A, n, B, P, selection, cut, pstart.trans start, psteps, prest, pfour,
    ppair, large, mono⟩

end Boltzmann.Molecule.RawIncidence

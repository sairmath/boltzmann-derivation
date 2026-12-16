module

public import Boltzmann.Molecule.Cutting.Prop1218StageOne
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoUpper
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoUpShapes
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoFullBudget

/-!
# Section 13.5, Stage 2: the counted upper finishing producer

Source: arXiv:2408.07818v3, printed page 167. The upper layer is processed
by UP after the lower layer has been removed. Its execution and original
Four budget are constructed here for general C/O molecules. The joint
Stage 1 theorem keeps the same previously produced run and UD output.

The separate lower execution remains an explicit input only to the
composition lemma. That lemma does not assert a 3COMPDN producer or its
Proposition 13.7 gain. The original universal obligation is unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Produce the actual upper finishing tally and charge its Four outputs
to the original whole-state full upper components. Neither the terminal
trace nor a numerical output bound is supplied by the caller. -/
theorem proposition1218_stageTwo_upper_exists_tally
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    (inv : M.proposition1218StageOneInvariant hbond U) :
    ∃ T : M.proposition1217Tally, T.start = U.upper ∧
      T.fourCount ≤ M.proposition1217FullComponentNumber U ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 := by
  classical
  have noTop := inv.noTop_upper hpath
  obtain ⟨steps, fin, T, trace, _, start, recorded, four, _⟩ :=
    proposition1218_up_exists_complete_tally hpath hacyclic hreg htop hbottom hnoTwo
      U.upper noTop
  have upInv : M.UpInvariant (⟨U.upper, ∅, ∅⟩ : UpState M) :=
    ⟨Finset.empty_subset _, Or.inl ⟨rfl, rfl⟩,
      fun n equal => False.elim ((Finset.singleton_ne_empty n) equal.symm)⟩
  have mono : M.MonoProperty (⟨U.upper, ∅, ∅⟩ : UpState M) := by
    constructor
    · intro p member
      simp only [Finset.empty_sdiff, Finset.notMem_empty] at member
    · simpa only [Finset.empty_sdiff, Finset.sdiff_empty] using noTop
  have noExceptional := proposition1218_upRun_tally_exceptionalCounts_eq_zero
    hpath hacyclic hreg htop hbottom hnoTwo trace upInv mono recorded
  refine ⟨T, start, ?_, noExceptional⟩
  rw [four]
  exact proposition1218_upTrace_count_le_fullComponentNumber hpath hacyclic hreg htop
    hbottom trace.upTrace upInv mono (Finset.Subset.refl U.upper)

/-- Append the constructed upper execution to an actual lower prefix.
This is a composition interface, not an existence claim for that prefix.
It preserves every good output already produced by the supplied prefix. -/
theorem proposition1218_stageTwo_finish_after_lower_run
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    (inv : M.proposition1218StageOneInvariant hbond U)
    (L : M.proposition1217Run) (start : L.start = U.state)
    (remaining : L.remaining = U.upper) :
    ∃ T : M.proposition1217Tally, T.start = U.state ∧
      T.steps.take L.steps.length = L.steps ∧
      T.fourCount ≤ L.fourCount + M.proposition1217FullComponentNumber U ∧
      ∀ (d : ℕ) (D : M.SplittingData d), L.goodCount D ≤ T.goodCount D := by
  obtain ⟨upper, upperStart, upperFour, _⟩ :=
    proposition1218_stageTwo_upper_exists_tally hpath hacyclic hreg htop hbottom hnoTwo U inv
  have middle : upper.start = L.remaining := upperStart.trans remaining.symm
  refine ⟨L.appendTally upper middle, start, ?_, ?_, ?_⟩
  · change (L.steps ++ upper.steps).take L.steps.length = L.steps
    simp
  · rw [proposition1217_appendTally_fourCount]
    exact Nat.add_le_add_left upperFour _
  · intro d D
    rw [proposition1217_appendTally_goodCount]
    exact Nat.le_add_right _ _

/-- The literal small Stage 1 branch and its upper finishing tally use
the same produced run and output partition. The tally starts at `V.upper`,
so it is ready only after the separate lower branch has been executed.
All connection and component counters are the original source counters. -/
theorem proposition1218_stageOne_exists_upper_finishing
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    {rho3 cTwo cFive : ℝ} (red : M.proposition1217ReductionTwo hbond U rho3 cFive)
    (small : ((M.proposition1218SourceUpperTwoConnections U).card : ℝ) ≤ cTwo⁻¹ * rho3)
    (constants : 2 * cTwo⁻¹ * rho3 ≤ rho3 / 20) :
    ∃ (R : M.proposition1217Run) (V : M.proposition1217UD) (T : M.proposition1217Tally),
      R.start = U.state ∧ R.remaining = V.state ∧
      V.state ⊆ U.state ∧ V.upper = U.upper ∩ V.state ∧ V.lower = U.lower ∩ V.state ∧
      M.proposition1217IsCanonicalUD hbond V ∧
      M.proposition1218SourceUpperTwoConnections V = ∅ ∧
      (R.fourCount : ℝ) ≤ cTwo⁻¹ * rho3 ∧
      (M.proposition1217FullComponentNumber V : ℝ) ≤ 10 * cFive⁻¹ * rho3 ∧
      rho3 / 5 ≤ ((M.proposition1218GoodUDConnections V).card : ℝ) ∧
      T.start = V.upper ∧ T.fourCount ≤ M.proposition1217FullComponentNumber V ∧
      (T.fourCount : ℝ) ≤ 10 * cFive⁻¹ * rho3 ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      (∀ e : M.Edge, M.proposition1217IsGoodUDConnection V e ↔
        M.proposition1218PostCutGoodUDConnection V e) := by
  obtain ⟨R, V, start, remaining, subset, upper, lower, canonical, noSeeds,
    four, full, good, _, postcut⟩ :=
    proposition1218_stageOne_exists_source_bound hpath hacyclic hreg htop hbottom hnoTwo
      U red small constants
  obtain ⟨T, tallyStart, tallyFour, noB, noFortyFour⟩ :=
    proposition1218_stageTwo_upper_exists_tally hpath hacyclic hreg htop hbottom hnoTwo V
      (proposition1218StageOneInvariant_of_canonical canonical)
  exact ⟨R, V, T, start, remaining, subset, upper, lower, canonical, noSeeds,
    four, full, good, tallyStart, tallyFour, (Nat.cast_le.mpr tallyFour).trans full,
    noB, noFortyFour, postcut⟩

end Boltzmann.Molecule.RawIncidence

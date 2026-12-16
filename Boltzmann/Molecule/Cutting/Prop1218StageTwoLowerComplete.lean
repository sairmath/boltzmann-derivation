module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoLowerRun
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoLowerReplay
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoFinishing

/-!
# Qualitative completion with a produced whole-state lower prefix

The highest-lower singleton producer fills the lower-prefix input of the
previous finishing interface. The same original Run and Tally counters
record the actual concatenation, including the same Stage 1 run and output.
This constructs a complete elementary cutting without an execution or
output certificate from the caller.

Its lower Four budget is only the number of lower atoms. This is not the
Stage 2 3COMPDN algorithm or its ov-component gain, and does not prove the
quantitative conclusion of Proposition 12.18 or discharge its obligation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The lower prefix is produced internally before using the previous
upper finishing interface. The completed tally keeps the actual lower
steps and every Good output counted on those steps. -/
theorem proposition1218_stageTwo_exists_basic_complete_tally
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    (inv : M.proposition1218StageOneInvariant hbond U) :
    ∃ (L : M.proposition1217Run) (T : M.proposition1217Tally),
      L.start = U.state ∧ L.remaining = U.upper ∧ L.steps.length = U.lower.card ∧
      L.fourCount ≤ U.lower.card ∧ T.start = U.state ∧
      T.steps.take L.steps.length = L.steps ∧
      T.fourCount ≤ U.lower.card + M.proposition1217FullComponentNumber U ∧
      List.Forall₂ (fun C sa => C = (CutComponent.remainderOf M sa.1).piece sa.2)
        (((CutComponent.remainderOf M U.state).piece U.lower).replayPieces L.steps)
        L.steps ∧
      ((CutComponent.remainderOf M U.state).piece U.lower).replayLegal L.steps ∧
      ∀ (d : ℕ) (D : M.SplittingData d), L.goodCount D ≤ T.goodCount D := by
  obtain ⟨L, start, remaining, length, four, singletons, _⟩ :=
    proposition1218_stageTwo_lower_exists_run hpath hacyclic hreg htop hbottom U inv
  have within : ∀ sa ∈ L.steps, sa.2 ⊆ U.lower := by
    intro sa entry
    obtain ⟨n, member, singleton⟩ := singletons sa entry
    rw [singleton]
    exact Finset.singleton_subset_iff.mpr member
  obtain ⟨replay, legal⟩ := L.lowerReplay U.lower within
  rw [start] at replay legal
  obtain ⟨T, tallyStart, recorded, tallyFour, good⟩ :=
    proposition1218_stageTwo_finish_after_lower_run hpath hacyclic hreg htop hbottom
      hnoTwo U inv L start remaining
  exact ⟨L, T, start, remaining, length, four, tallyStart, recorded,
    tallyFour.trans (Nat.add_le_add_right four _), replay, legal, good⟩

/-- The source small Stage 1 branch has a genuine complete cutting on
the same `R,V`. This basic completion exposes the extra `V.lower.card`
cost instead of claiming the still missing 3COMPDN quantitative gain.
Both the Stage 1 prefix and the produced lower prefix occur verbatim. -/
theorem proposition1218_stageOne_exists_basic_complete_tally
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    {rho3 cTwo cFive : ℝ} (red : M.proposition1217ReductionTwo hbond U rho3 cFive)
    (small : ((M.proposition1218SourceUpperTwoConnections U).card : ℝ) ≤ cTwo⁻¹ * rho3)
    (constants : 2 * cTwo⁻¹ * rho3 ≤ rho3 / 20) :
    ∃ (R : M.proposition1217Run) (V : M.proposition1217UD)
      (L : M.proposition1217Run) (T : M.proposition1217Tally),
      R.start = U.state ∧ R.remaining = V.state ∧
      M.proposition1217IsCanonicalUD hbond V ∧
      M.proposition1218SourceUpperTwoConnections V = ∅ ∧
      (R.fourCount : ℝ) ≤ cTwo⁻¹ * rho3 ∧
      rho3 / 5 ≤ ((M.proposition1218GoodUDConnections V).card : ℝ) ∧
      L.start = V.state ∧ L.remaining = V.upper ∧ L.steps.length = V.lower.card ∧
      T.start = U.state ∧ T.steps.take R.steps.length = R.steps ∧
      (T.steps.drop R.steps.length).take L.steps.length = L.steps ∧
      (T.fourCount : ℝ) ≤ cTwo⁻¹ * rho3 + V.lower.card + 10 * cFive⁻¹ * rho3 ∧
      ∀ (d : ℕ) (D : M.SplittingData d), L.goodCount D ≤ T.goodCount D := by
  obtain ⟨R, V, start, remaining, _, _, _, canonical, noSeeds,
    four, full, good, _, _⟩ :=
    proposition1218_stageOne_exists_source_bound hpath hacyclic hreg htop hbottom hnoTwo
      U red small constants
  obtain ⟨L, Q, lowerStart, lowerRemaining, lowerLength, _, tallyStart,
    lowerRecorded, tallyFour, _, _, lowerGood⟩ :=
    proposition1218_stageTwo_exists_basic_complete_tally hpath hacyclic hreg htop hbottom
      hnoTwo V (proposition1218StageOneInvariant_of_canonical canonical)
  have middle : Q.start = R.remaining := tallyStart.trans remaining.symm
  let T := R.appendTally Q middle
  refine ⟨R, V, L, T, start, remaining, canonical, noSeeds, four, good,
    lowerStart, lowerRemaining, lowerLength, start, ?_, ?_, ?_, ?_⟩
  · change (R.steps ++ Q.steps).take R.steps.length = R.steps
    simp
  · change ((R.steps ++ Q.steps).drop R.steps.length).take L.steps.length = L.steps
    simpa only [List.drop_left] using lowerRecorded
  · have bound : (Q.fourCount : ℝ) ≤ (V.lower.card : ℝ) +
        (M.proposition1217FullComponentNumber V : ℝ) := by
      exact_mod_cast tallyFour
    change ((R.appendTally Q middle).fourCount : ℝ) ≤ _
    rw [proposition1217_appendTally_fourCount, Nat.cast_add]
    linarith
  · intro d D
    change L.goodCount D ≤ (R.appendTally Q middle).goodCount D
    rw [proposition1217_appendTally_goodCount]
    exact (lowerGood d D).trans (Nat.le_add_left _ _)

end Boltzmann.Molecule.RawIncidence

module

public import Boltzmann.Molecule.Cutting.Prop1215ActualThinInnerPrefix
public import Boltzmann.Molecule.Cutting.Prop1215InnerTraceStrongCleanup

/-!
# One actual thin band executes the inner prefix and strong UD cleanup

The original thin source constructs its actual free band once. Append the
strong zero-Four cleanup on the exact terminal state of its four-block
prefix. Retain all four chronological blocks, original source charges and
cleanup survivor laws. The resulting run preserves all Y and its freedom;
its remaining UD source is ready for the original-D tail and source counts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- The same actual thin band runs all Option 1 inner blocks and its
strong UD cleanup, with total Four charged to the original source regions. -/
theorem q1215_actual_thin_band_option1_run
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (full : data.IsFull) (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (lower upper : ThinLayer data.layers.bounds) (Y : Finset data.incidence.Atom)
    (geometry : data.incidence.Opt1Geometry (q1215_source_thin_setup data wf R lower upper Y)) :
    let source := q1215_source_thin_setup data wf R lower upper Y
    let A := R.atomsThinIcc lower upper
    let free := generalCutOutputData data wf A true
    let C := q1215_actual_free_band_setup data wf R lower upper Y
    let M := free.incidence
    let S₀ := Finset.univ \ C.outside
    ∃ (cuts closingCuts : List M.Atom) (S T : Finset M.Atom)
        (outside sweep isolated closing P cleanup Q : M.proposition1217Run),
      (M.Section15MaintrDegreeTwoRun S₀ S₀ cuts S ∧
      M.Section15MaintrDegreeTwoRun (S \ C.isolated) (S \ C.isolated) closingCuts T ∧
      outside.start = Finset.univ ∧ outside.remaining = S₀ ∧
      sweep.start = S₀ ∧ sweep.remaining = S ∧
      sweep.steps = M.proposition1218DegreeTwoSteps S₀ cuts ∧
      (∀ sa ∈ sweep.steps, M.PieceIsTwo sa.1 sa.2) ∧ sweep.fourCount = 0 ∧
      isolated.start = S ∧ isolated.remaining = S \ C.isolated ∧
      closing.start = S \ C.isolated ∧ closing.remaining = T ∧
      closing.steps = M.proposition1218DegreeTwoSteps (S \ C.isolated) closingCuts ∧
      (∀ sa ∈ closing.steps, M.PieceIsTwo sa.1 sa.2) ∧ closing.fourCount = 0 ∧
      P.start = Finset.univ ∧ P.remaining = T ∧
      P.steps = ((outside.steps ++ sweep.steps) ++ isolated.steps) ++ closing.steps ∧
      P.fourCount = outside.fourCount + isolated.fourCount ∧
      outside.fourCount ≤ data.incidence.bondComponentNumber source.outside ∧
      isolated.fourCount ≤ data.incidence.layerSelectionIsolatedComponentNumber (R.atomsAtThin lower)
        (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper) ∧
      (∀ sa ∈ P.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      T ⊆ C.band \ C.isolated ∧ (∀ a ∈ T, M.degreeIn T a ≠ 2) ∧
      M.NoCTopFixedEndIn T (T ∩ C.upZone) ∧
      M.NoCBottomFixedEndIn T (T ∩ C.refinement.atomsAtThin C.zetaD)) ∧
      cleanup.start = T ∧ cleanup.remaining ⊆ T ∧ C.upSet T ⊆ cleanup.remaining ∧
      M.NoCBottomFixedEndIn cleanup.remaining (C.downSet T ∩ cleanup.remaining) ∧
      (∀ a ∈ C.downSet T ∩ cleanup.remaining, M.degreeIn cleanup.remaining a ≠ 2) ∧
      (∀ K ∈ M.proposition1218StageTwoLowerComponents cleanup.remaining (C.downSet T ∩ cleanup.remaining),
        2 ≤ (M.udIntactBondsBetween C.hbond cleanup.remaining K (C.upSet T)).card ∨
          (M.udIntactBondsBetween C.hbond cleanup.remaining K (C.upSet T)).card = 1 ∧
            ∃ n ∈ K, M.degreeIn cleanup.remaining n = 3) ∧
      cleanup.fourCount = 0 ∧
      (∀ p : M.Port, M.portAtom p ∈ cleanup.remaining → M.portForm cleanup.remaining p = M.portForm T p) ∧
      (∀ n ∈ cleanup.remaining, M.degreeIn cleanup.remaining n = M.degreeIn T n) ∧
      Q.start = Finset.univ ∧ Q.remaining = cleanup.remaining ∧ Q.steps = P.steps ++ cleanup.steps ∧
      Q.fourCount = outside.fourCount + isolated.fourCount ∧
      Q.fourCount ≤ data.incidence.bondComponentNumber source.outside +
        data.incidence.layerSelectionIsolatedComponentNumber (R.atomsAtThin lower)
          (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper) ∧
      (∀ sa ∈ Q.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      C.Ycomp ⊆ Q.remaining ∧ M.yfeNoFixedEndIn Q.remaining (Q.remaining ∩ C.Ycomp) := by
  intro source A free C M S₀
  let wfFree := generalCutOutputData_wellFormed data wf A true
  have regularFree := generalCutOutputData_isRegular data wf A regular true
  have noTwoFree := p1218_actual_output_noTwoOvSegments data wf noTwo A true
  obtain ⟨nativeGeometry, nativeFull, whole⟩ :=
    q1215_actual_free_band_setup_source data wf full R empty lower upper Y geometry
  obtain ⟨cuts, closingCuts, S, T, outside, sweep, isolated, closing, P,
    firstTrace, closingTrace, outsideStart, outsideEnd, sweepStart, sweepEnd, sweepSteps,
    sweepTwo, sweepZero, isolatedStart, isolatedEnd, closingStart, closingEnd, closingSteps,
    closingTwo, closingZero, pStart, pEnd, steps, exactCost, outsideBudget, isolatedBudget,
    shapes, finalInside, terminal, finalTop, finalBottom⟩ :=
    q1215_actual_thin_band_inner_prefix data wf regular noTwo full R empty lower upper Y geometry
  obtain ⟨cleanup, cleanupStart, inside, keep, noBottom, lowerTerminal, strong, zero,
    cleanupShapes, forms, degrees, _origin, keepY, freeY⟩ :=
    q1215_option1_inner_traces_currentStrongCleanup wfFree.linePathWellFormed wfFree.parentAcyclic
      regularFree wfFree.atomsHaveTwoTopPorts wfFree.atomsHaveTwoBottomPorts noTwoFree
      nativeFull nativeGeometry whole firstTrace closingTrace terminal
  have middle : cleanup.start = P.remaining := cleanupStart.trans pEnd.symm
  let Q := P.appendRun cleanup middle
  have qEnd : Q.remaining = cleanup.remaining := P.appendRun_remaining cleanup middle
  have qCost : Q.fourCount = outside.fourCount + isolated.fourCount := by
    change (P.appendRun cleanup middle).fourCount = _
    rw [proposition1217Run.appendRun_fourCount, zero, Nat.add_zero, exactCost]
  refine ⟨cuts, closingCuts, S, T, outside, sweep, isolated, closing, P, cleanup, Q,
    ⟨firstTrace, closingTrace, outsideStart, outsideEnd, sweepStart, sweepEnd, sweepSteps,
      sweepTwo, sweepZero, isolatedStart, isolatedEnd, closingStart, closingEnd, closingSteps,
      closingTwo, closingZero, pStart, pEnd, steps, exactCost, outsideBudget, isolatedBudget,
      shapes, finalInside, terminal, finalTop, finalBottom⟩,
    cleanupStart, inside, keep, noBottom, lowerTerminal, strong, zero, forms, degrees,
    pStart, qEnd, rfl, qCost, ?_, ?_, ?_, ?_⟩
  · rw [qCost]
    exact Nat.add_le_add outsideBudget isolatedBudget
  · intro sa member
    change sa ∈ P.steps ++ cleanup.steps at member
    rcases List.mem_append.mp member with earlier | last
    · exact shapes sa earlier
    · rcases cleanupShapes sa last with two | three | pair
      · exact Or.inl two
      · exact Or.inr (Or.inl three)
      · exact Or.inr (Or.inr (Or.inr pair))
  · simpa only [qEnd] using keepY
  · simpa only [qEnd] using freeY

end Boltzmann.Molecule.RawIncidence

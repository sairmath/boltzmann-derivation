module

public import Boltzmann.Molecule.Cutting.Prop1215ActualIsolatedDownEntry
public import Boltzmann.Molecule.Cutting.Prop1215IsolatedCutGuards
public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeUpRun

/-!
# Construct the actual inner Option 1 prefix from the full free band

Run actual free UP on the middle-outside selection. Replay the same first
degree-two sweep, run actual current-free isolated DOWN once, and replay
one terminal closing sweep. Both sweeps consist of literal elementary {2}
steps and contribute zero Four cost. The same concatenated original run
retains the exact four chronological blocks and pays only the original
outside component count and original isolated-family count.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- The actual inner prefix is constructed from source geometry, with
exact chronology, terminal state, elementary shapes and source Four costs. -/
theorem q1215_actual_option1_inner_prefix
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (full : data.IsFull) (C : data.incidence.Opt1Setup)
    (geometry : data.incidence.Opt1Geometry C)
    (whole : C.refinement.atomsThinIcc C.zetaD C.zetaU = Finset.univ) :
    let M := data.incidence
    let S₀ := Finset.univ \ C.outside
    ∃ (cuts closingCuts : List M.Atom) (S T : Finset M.Atom)
        (outside sweep isolated closing P : M.proposition1217Run),
      M.Section15MaintrDegreeTwoRun S₀ S₀ cuts S ∧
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
      outside.fourCount ≤ M.bondComponentNumber C.outside ∧
      isolated.fourCount ≤ M.layerSelectionIsolatedComponentNumber (C.refinement.atomsAtThin C.zetaD)
        (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsThinIoo C.zetaD C.zetaU) ∧
      (∀ sa ∈ P.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      T ⊆ C.band \ C.isolated ∧ (∀ a ∈ T, M.degreeIn T a ≠ 2) ∧
      M.NoCTopFixedEndIn T (T ∩ C.upZone) ∧
      M.NoCBottomFixedEndIn T (T ∩ C.refinement.atomsAtThin C.zetaD) := by
  intro M S₀
  have initialNoTop : M.NoCTopFixedEndIn Finset.univ C.outside := by
    intro p _ _ _ fixed
    rw [M.portForm_univ] at fixed
    exact M.isFull_iff_no_fixedEnd.mp full _ fixed
  obtain ⟨_upSteps, _upFin, _outsideNative, outside, _upTrace, _upEmpty, _outNativeStart,
    _outNativeSteps, _outNativeFour, _outNoB, _outNo44, outsideStart, outsideEnd,
    _outsideSteps, _outsideFour, outsideBudget, outsideShapes, _outsideCuts⟩ :=
    q1215_actual_free_up_original_run data wf regular noTwo C.hbond C.outside initialNoTop
  obtain ⟨cuts, S, firstTrace, _nodup, _length, _remaining, inBand, _firstTerminal,
    _downFin, _t, _f, _p, _downTally, _nativeDown, isolated, _downTrace, _downEmpty,
    _downStart, _downFour, _nativeStart, _nativeEnd, _nativeSteps,
    isolatedStart, isolatedEnd, _isolatedSteps, _isolatedFour, isolatedBudget, isolatedShapes⟩ :=
    q1215_actual_option1_sweep_then_isolated_down data wf regular noTwo full C
      geometry.parentThin geometry.zeta_lt whole
  have topEntry := q1215_option1_upZone_noTop_after_middle M wf.linePathWellFormed full C
    geometry.topSegment
  have bottomEntry := q1215_thin_lower_noBottom_after_middle M C.refinement wf.linePathWellFormed
    full geometry.parentThin C.zetaD C.zetaU whole C.Ycomp
  obtain ⟨sweep, sweepStart, sweepEnd, sweepSteps, sweepTwo, afterTop, afterBottom⟩ :=
    q1215_option1_inner_degreeTwo_run_two M wf.linePathWellFormed wf.parentAcyclic regular
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts C geometry.parentThin whole
      geometry.topSegment firstTrace (q1215_after_middle_subset_option1_band M C whole)
      topEntry bottomEntry
  have isolatedEnd' : isolated.remaining = S \ C.isolated := by
    rw [isolatedEnd]
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  obtain ⟨closingTop, closingBottom⟩ := q1215_option1_guards_after_isolated M wf.linePathWellFormed
    C geometry whole S afterTop afterBottom
  obtain ⟨closingCuts, T, closingTrace, terminal⟩ :=
    M.section15MaintrDegreeTwo_exists_terminal (S \ C.isolated) (S \ C.isolated)
  obtain ⟨closing, closingStart, closingEnd, closingSteps, closingTwo, finalTop, finalBottom⟩ :=
    q1215_option1_inner_degreeTwo_run_two M wf.linePathWellFormed wf.parentAcyclic regular
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts C geometry.parentThin whole
      geometry.topSegment closingTrace (Finset.sdiff_subset.trans inBand) closingTop closingBottom
  have firstMiddle : sweep.start = outside.remaining := sweepStart.trans outsideEnd.symm
  let first := outside.appendRun sweep firstMiddle
  have firstEnd : first.remaining = S :=
    (outside.appendRun_remaining sweep firstMiddle).trans sweepEnd
  have secondMiddle : isolated.start = first.remaining := isolatedStart.trans firstEnd.symm
  let second := first.appendRun isolated secondMiddle
  have secondEnd : second.remaining = S \ C.isolated :=
    (first.appendRun_remaining isolated secondMiddle).trans isolatedEnd'
  have lastMiddle : closing.start = second.remaining := closingStart.trans secondEnd.symm
  let P := second.appendRun closing lastMiddle
  have sweepZero := p1218_run_fourCount_eq_zero_of_two sweep sweepTwo
  have closingZero := p1218_run_fourCount_eq_zero_of_two closing closingTwo
  have exactCost : P.fourCount = outside.fourCount + isolated.fourCount := by
    change (second.appendRun closing lastMiddle).fourCount = _
    rw [proposition1217Run.appendRun_fourCount, closingZero, Nat.add_zero]
    change (first.appendRun isolated secondMiddle).fourCount = _
    rw [proposition1217Run.appendRun_fourCount]
    change (outside.appendRun sweep firstMiddle).fourCount + isolated.fourCount = _
    rw [proposition1217Run.appendRun_fourCount, sweepZero, Nat.add_zero]
  have steps : P.steps = ((outside.steps ++ sweep.steps) ++ isolated.steps) ++ closing.steps := rfl
  refine ⟨cuts, closingCuts, S, T, outside, sweep, isolated, closing, P,
    firstTrace, closingTrace, outsideStart, outsideEnd, sweepStart, sweepEnd, sweepSteps,
    sweepTwo, sweepZero, isolatedStart, isolatedEnd', closingStart, closingEnd, closingSteps,
    closingTwo, closingZero, outsideStart,
    (second.appendRun_remaining closing lastMiddle).trans closingEnd, steps,
    exactCost, outsideBudget, isolatedBudget, ?_, ?_, ?_, finalTop, finalBottom⟩
  · intro sa entry
    rw [steps] at entry
    rcases List.mem_append.mp entry with earlier | last
    · rcases List.mem_append.mp earlier with earlier | isolatedEntry
      · rcases List.mem_append.mp earlier with outsideEntry | sweepEntry
        · exact outsideShapes sa outsideEntry
        · exact Or.inl (sweepTwo sa sweepEntry)
      · exact isolatedShapes sa isolatedEntry
    · exact Or.inl (closingTwo sa last)
  · intro a member
    have kept := Finset.mem_sdiff.mp (closingTrace.remaining_subset member)
    exact Finset.mem_sdiff.mpr ⟨inBand kept.1, kept.2⟩
  · intro a member
    exact terminal a (Finset.mem_inter.mpr ⟨closingTrace.remaining_subset member, member⟩)

end Boltzmann.Molecule.RawIncidence

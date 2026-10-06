module

public import Boltzmann.Estimates.Prop1215ActualBoundaryEntries
public import Boltzmann.Molecule.Cutting.Prop1215ActualIsolatedDownEntry
public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeUpRun

/-!
# Actual Option 1 inner prefix with boundary-only sweeps

Construct the four chronological blocks: middle-outside free UP, an actual
boundary-only degree-two sweep, current-free isolated DOWN, and a closing
boundary-only sweep. Source thin order derives all endpoint guards and
source component counts pay the Four cost. No Opt1Geometry or all-port
segment-zone premise is required. Terminality is only asserted on the
boundaries; Y survival and the full canonical conclusion remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- The actual inner prefix is constructed from actual thin order, with
exact chronology, terminal state, elementary shapes and source Four costs. -/
theorem q1215_actual_boundary_option1_inner_prefix
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (full : data.IsFull) (C : data.incidence.Opt1Setup)
    (ordered : ∀ a b : data.incidence.Atom, data.incidence.Parent a b →
      (C.refinement.thinLayer b).Le (C.refinement.thinLayer a))
    (zetaOrdered : C.zetaD.Lt C.zetaU)
    (whole : C.refinement.atomsThinIcc C.zetaD C.zetaU = Finset.univ) :
    let M := data.incidence
    let S₀ := Finset.univ \ C.outside
    let boundary := C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsAtThin C.zetaD
    ∃ (cuts closingCuts : List M.Atom) (S T : Finset M.Atom)
        (outside sweep isolated closing P : M.proposition1217Run),
      M.Section15MaintrDegreeTwoRun boundary S₀ cuts S ∧
      M.Section15MaintrDegreeTwoRun boundary (S \ C.isolated) closingCuts T ∧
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
      T ⊆ C.band \ C.isolated ∧ (∀ a ∈ boundary ∩ T, M.degreeIn T a ≠ 2) ∧
      M.NoCTopFixedEndIn T (T ∩ C.refinement.atomsAtThin C.zetaU) ∧
      M.NoCBottomFixedEndIn T (T ∩ C.refinement.atomsAtThin C.zetaD) := by
  intro M S₀ boundary
  have initialNoTop : M.NoCTopFixedEndIn Finset.univ C.outside := by
    intro p _ _ _ fixed
    rw [M.portForm_univ] at fixed
    exact M.isFull_iff_no_fixedEnd.mp full _ fixed
  obtain ⟨_upSteps, _upFin, _outsideNative, outside, _upTrace, _upEmpty, _outNativeStart,
    _outNativeSteps, _outNativeFour, _outNoB, _outNo44, outsideStart, outsideEnd,
    _outsideSteps, _outsideFour, outsideBudget, outsideShapes, _outsideCuts⟩ :=
    q1215_actual_free_up_original_run data wf regular noTwo C.hbond C.outside initialNoTop
  obtain ⟨topEntry, bottomEntry⟩ :=
    q1215_actual_boundary_middle_entry wf.linePathWellFormed full C ordered
  obtain ⟨cuts, S, sweep, firstTrace, _firstTerminal, sweepStart, sweepEnd, sweepSteps,
    sweepTwo, sweepZero, _sweepNoA, afterTop, afterBottom⟩ :=
    q1215_actual_boundary_degreeTwo_exists wf.linePathWellFormed wf.parentAcyclic regular
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts C.refinement ordered
      C.zetaD C.zetaU whole S₀ topEntry bottomEntry
  have inBand : S ⊆ C.band :=
    firstTrace.remaining_subset.trans (q1215_after_middle_subset_option1_band M C whole)
  have isolatedNoBottom : M.NoCBottomFixedEndIn S (S ∩ C.isolated) := by
    intro p member kind side fixed
    have lower := (Finset.mem_sdiff.mp (Finset.mem_inter.mp member).2).1
    exact afterBottom p (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp member).1, lower⟩)
      kind side fixed
  obtain ⟨downFin, dt, df, dp, downTally, _nativeDown, isolated, downTrace, _downEmpty,
    _downStart, downFour, _nativeStart, _nativeEnd, _nativeSteps,
    isolatedStart, isolatedEnd, _isolatedSteps, isolatedFour, _nativeBudget, isolatedShapes⟩ :=
    q1215_actual_current_free_down_original_run data wf regular noTwo S (S ∩ C.isolated)
      Finset.inter_subset_left isolatedNoBottom
  have nativeBudget := q1215_actual_option1_isolated_down_four_bound data wf regular C
    zetaOrdered S inBand isolatedNoBottom downFin dt df dp downTrace
  have isolatedBudget : isolated.fourCount ≤
      M.layerSelectionIsolatedComponentNumber (C.refinement.atomsAtThin C.zetaD)
        (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsThinIoo C.zetaD C.zetaU) :=
    (isolatedFour.trans downFour).le.trans nativeBudget
  have isolatedEnd' : isolated.remaining = S \ C.isolated := by
    rw [isolatedEnd]
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  obtain ⟨closingTop, closingBottom⟩ := q1215_actual_boundary_isolated_entry
    wf.linePathWellFormed C ordered zetaOrdered whole S afterTop afterBottom
  obtain ⟨closingCuts, T, closing, closingTrace, terminal, closingStart, closingEnd,
    closingSteps, closingTwo, closingZero, _closingNoA, finalTop, finalBottom⟩ :=
    q1215_actual_boundary_degreeTwo_exists wf.linePathWellFormed wf.parentAcyclic regular
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts C.refinement ordered
      C.zetaD C.zetaU whole (S \ C.isolated) closingTop closingBottom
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
    exact terminal a member

end Boltzmann.HardSphere

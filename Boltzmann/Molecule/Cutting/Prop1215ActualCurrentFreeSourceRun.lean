module

public import Boltzmann.Molecule.Cutting.Prop1215ActualCurrentFreeSourceBudget

/-!
# Actual current free block producers with original source costs

Use each existing actual current-state producer exactly once and charge its
recorded execution by the original full-component injection. Every literal
native/original step and exact remainder is retained. The returned Four
budget is now the original selected component number, without assuming a
native count comparison or replacing the execution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- The same current UP execution, with its original selected-component budget. -/
theorem q1215_actual_current_free_up_source_run
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (S A : Finset data.incidence.Atom) (inside : A ⊆ S)
    (sourceNoTop : data.incidence.NoCTopFixedEndIn S A) :
    let fixed := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let decode := fun a : fixed.incidence.Atom => (atoms a).val
    let B := Finset.univ.filter (fun a => decode a ∈ A)
    let free := generalCutOutputData fixed (generalCutOutputData_wellFormed data wf Sᶜ false) B true
    let freeAtoms := generalCutOutputAtomEquiv fixed (generalCutOutputData_wellFormed data wf Sᶜ false) B true
    let freeDecode := fun a : free.incidence.Atom => (freeAtoms a).val
    ∃ (steps : List (UpState free.incidence × Finset free.incidence.Atom))
        (fin : UpState free.incidence) (tally : free.incidence.proposition1217Tally)
        (nativeR : fixed.incidence.proposition1217Run) (R : data.incidence.proposition1217Run),
      free.incidence.ToyUpRun (⟨Finset.univ, ∅, ∅⟩ : UpState free.incidence) steps fin ∧
      fin.remaining = ∅ ∧ tally.start = Finset.univ ∧
      tally.steps = free.incidence.proposition1218UpCutSteps steps ∧
      nativeR.start = Finset.univ ∧ nativeR.remaining = Finset.univ \ B ∧
      nativeR.steps = tally.steps.map (fun sa => (Finset.univ \ (B \ sa.1.image freeDecode), sa.2.image freeDecode)) ∧
      R.start = S ∧ R.remaining = S \ A ∧
      R.steps = nativeR.steps.map (fun sa => (sa.1.image decode, sa.2.image decode)) ∧
      R.fourCount = tally.fourCount ∧ R.fourCount ≤ data.incidence.bondComponentNumber A ∧
      (∀ sa ∈ R.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
        data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) := by
  intro fixed atoms decode B free freeAtoms freeDecode
  obtain ⟨steps, fin, tally, nativeR, R, trace, empty, start, recorded, nativeStart, nativeEnd,
    nativeSteps, rStart, rEnd, rSteps, four, _nativeBudget, shapes⟩ :=
    q1215_actual_current_free_up_original_run data wf regular noTwo S A inside sourceNoTop
  have count := proposition1218_upRun_fourCount_eq recorded
  have budget := q1215_actual_current_free_up_source_four_bound data wf regular S A inside sourceNoTop
    steps fin trace
  have sourceBudget : R.fourCount ≤ data.incidence.bondComponentNumber A := by
    exact (four.trans count).le.trans budget
  exact ⟨steps, fin, tally, nativeR, R, trace, empty, start, recorded, nativeStart, nativeEnd,
    nativeSteps, rStart, rEnd, rSteps, four, sourceBudget, shapes⟩

/-- The same current DOWN execution, with its original selected-component budget. -/
theorem q1215_actual_current_free_down_source_run
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (S A : Finset data.incidence.Atom) (inside : A ⊆ S)
    (sourceNoBottom : data.incidence.NoCBottomFixedEndIn S A) :
    let fixed := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let decode := fun a : fixed.incidence.Atom => (atoms a).val
    let B := Finset.univ.filter (fun a => decode a ∈ A)
    let free := generalCutOutputData fixed (generalCutOutputData_wellFormed data wf Sᶜ false) B true
    let freeAtoms := generalCutOutputAtomEquiv fixed (generalCutOutputData_wellFormed data wf Sᶜ false) B true
    let freeDecode := fun a : free.incidence.Atom => (freeAtoms a).val
    ∃ (fin : DownState free.incidence) (t f p : ℕ) (tally : free.incidence.proposition1217Tally)
        (nativeR : fixed.incidence.proposition1217Run) (R : data.incidence.proposition1217Run),
      free.incidence.DownCountedRun (⟨Finset.univ, ∅, ∅⟩ : DownState free.incidence) fin t f p ∧
      fin.remaining = ∅ ∧ tally.start = Finset.univ ∧ tally.fourCount = f ∧
      nativeR.start = Finset.univ ∧ nativeR.remaining = Finset.univ \ B ∧
      nativeR.steps = tally.steps.map (fun sa => (Finset.univ \ (B \ sa.1.image freeDecode), sa.2.image freeDecode)) ∧
      R.start = S ∧ R.remaining = S \ A ∧
      R.steps = nativeR.steps.map (fun sa => (sa.1.image decode, sa.2.image decode)) ∧
      R.fourCount = tally.fourCount ∧ R.fourCount ≤ data.incidence.bondComponentNumber A ∧
      (∀ sa ∈ R.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
        data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) := by
  intro fixed atoms decode B free freeAtoms freeDecode
  obtain ⟨fin, t, f, p, tally, nativeR, R, trace, empty, start, tallyFour, nativeStart, nativeEnd,
    nativeSteps, rStart, rEnd, rSteps, four, _nativeBudget, shapes⟩ :=
    q1215_actual_current_free_down_original_run data wf regular noTwo S A inside sourceNoBottom
  have budget := q1215_actual_current_free_down_source_four_bound data wf regular S A inside sourceNoBottom
    fin t f p trace
  have sourceBudget : R.fourCount ≤ data.incidence.bondComponentNumber A := by
    exact (four.trans tallyFour).le.trans budget
  exact ⟨fin, t, f, p, tally, nativeR, R, trace, empty, start, tallyFour, nativeStart, nativeEnd,
    nativeSteps, rStart, rEnd, rSteps, four, sourceBudget, shapes⟩

end Boltzmann.Molecule.RawIncidence

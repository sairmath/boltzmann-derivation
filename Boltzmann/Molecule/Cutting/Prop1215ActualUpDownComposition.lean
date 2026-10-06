module

public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeUpRun
public import Boltzmann.Molecule.Cutting.Prop1215ActualFixedDownRun
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedTallyReplay

/-!
# The physical free-UP / fixed-DOWN branch of Option 1

Generate one UP execution on the actual free output and one counted DOWN
execution on the actual fixed output. Replay these same executions in the
physical free-first order. The complete original tally retains both literal
decoded lists, has no 33B or 44, and pays Four only to the selected source
components and original full components inside the complementary branch.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- One actual mixed cut produces its complete original tally with exact
chronological steps and the source-derived sum of the two Four charges. -/
theorem q1215_actual_up_down_original_tally
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (hbond : data.incidence.BondOrientationWellFormed)
    (A : Finset data.incidence.Atom)
    (sourceNoTop : data.incidence.NoCTopFixedEndIn Finset.univ A)
    (sourceNoBottom : data.incidence.NoCBottomFixedEndIn Aᶜ Aᶜ) :
    let free := generalCutOutputData data wf A true
    let fixed := generalCutOutputData data wf Aᶜᶜ false
    let freeAtoms := generalCutOutputAtomEquiv data wf A true
    let fixedAtoms := generalCutOutputAtomEquiv data wf Aᶜᶜ false
    let freeDecode := fun a : free.incidence.Atom => (freeAtoms a).val
    let fixedDecode := fun a : fixed.incidence.Atom => (fixedAtoms a).val
    ∃ (upSteps : List (UpState free.incidence × Finset free.incidence.Atom))
        (upFin : UpState free.incidence) (upT : free.incidence.proposition1217Tally)
        (downFin : DownState fixed.incidence) (t f p : ℕ)
        (downT : fixed.incidence.proposition1217Tally)
        (R : data.incidence.proposition1217Run) (Q T : data.incidence.proposition1217Tally),
      free.incidence.ToyUpRun ⟨Finset.univ, ∅, ∅⟩ upSteps upFin ∧ upFin.remaining = ∅ ∧
      upT.start = Finset.univ ∧ upT.steps = free.incidence.proposition1218UpCutSteps upSteps ∧
      fixed.incidence.DownCountedRun ⟨Finset.univ, ∅, ∅⟩ downFin t f p ∧ downFin.remaining = ∅ ∧
      downT.start = Finset.univ ∧ downT.fourCount = f ∧
      R.start = Finset.univ ∧ R.remaining = Aᶜ ∧
      R.steps = upT.steps.map (fun sa => (Finset.univ \ (A \ sa.1.image freeDecode), sa.2.image freeDecode)) ∧
      Q.start = Aᶜ ∧ Q.steps = downT.steps.map (fun sa => (sa.1.image fixedDecode, sa.2.image fixedDecode)) ∧
      T.start = Finset.univ ∧ T.steps = R.steps ++ Q.steps ∧
      T.fourCount = upT.fourCount + downT.fourCount ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      T.fourCount ≤ data.incidence.bondComponentNumber A +
        (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
          (∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c,
            data.incidence.degreeIn Finset.univ a = 4) ∧
          data.incidence.toyBondComponentAtoms Finset.univ c ⊆ Aᶜ)).card ∧
      (∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
        data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) := by
  intro free fixed freeAtoms fixedAtoms freeDecode fixedDecode
  let M := data.incidence
  obtain ⟨upSteps, upFin, upT, R, upRun, upEmpty, upStart, upRecorded, _upFour,
    _upNoB, _upNo44, rStart, rEnd, rSteps, rFour, upBound, rShapes, _rInside⟩ :=
    q1215_actual_free_up_original_run data wf regular noTwo hbond A sourceNoTop
  obtain ⟨downFin, t, f, p, downT, downRun, downEmpty, downStart, downFour,
    downNoB, downNo44, downBound⟩ :=
    q1215_actual_fixed_down_tally_of_noBottom data wf regular noTwo Aᶜ sourceNoBottom
  obtain ⟨Q, qStart, qSteps, qFour, _qNoB, _qNo44, qShapes⟩ :=
    p1218_actual_fixed_tally_original_tally data wf regular Aᶜ downT downStart downNoB downNo44
  have remaining : R.remaining = Aᶜ := by
    rw [rEnd]
    ext a
    simp
  have middle : Q.start = R.remaining := qStart.trans remaining.symm
  let T := R.appendTally Q middle
  have cost : T.fourCount = upT.fourCount + downT.fourCount := by
    rw [proposition1217_appendTally_fourCount, rFour, qFour]
  have shapes : ∀ sa ∈ T.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
      M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa member
    rcases List.mem_append.mp member with first | last
    · exact rShapes sa first
    · exact qShapes sa last
  have bound : T.fourCount ≤ M.bondComponentNumber A +
      (Finset.univ.filter (fun c : M.BondComponent Finset.univ =>
        (∀ a ∈ M.toyBondComponentAtoms Finset.univ c, M.degreeIn Finset.univ a = 4) ∧
        M.toyBondComponentAtoms Finset.univ c ⊆ Aᶜ)).card := by
    rw [cost, ← rFour, downFour]
    exact Nat.add_le_add upBound downBound
  refine ⟨upSteps, upFin, upT, downFin, t, f, p, downT, R, Q, T,
    upRun, upEmpty, upStart, upRecorded, downRun, downEmpty, downStart, downFour,
    rStart, remaining, rSteps, qStart, qSteps, rStart, rfl, cost, ?_, ?_, bound, shapes⟩
  · change T.steps.countP (fun sa => decide (M.PieceIsThirtyThreeB sa.1 sa.2)) = 0
    rw [List.countP_eq_zero]
    intro sa member
    simpa only [decide_eq_true_eq] using (p1218_lower_finish_noExceptional (shapes sa member)).1
  · change T.steps.countP (fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) = 0
    rw [List.countP_eq_zero]
    intro sa member
    simpa only [decide_eq_true_eq] using (p1218_lower_finish_noExceptional (shapes sa member)).2

end Boltzmann.Molecule.RawIncidence

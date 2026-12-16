module

public import Boltzmann.Molecule.Cutting.Prop1215IsolatedSweepEntry
public import Boltzmann.Molecule.Cutting.Prop1215ActualOption1IsolatedDownTrace

/-!
# The same terminal inner sweep produces the actual isolated DOWN block

Construct the inner sweep once from the full actual closed band. Its
proved side guard and band containment feed one actual current-fixed then
selected-free DOWN producer. Keep its literal native trace, native tally,
original replay, exact remainder and Four count, now charged to the exact
original isolated family. No terminal sweep, side guard or numerical
output budget is assumed. The sweep's own elementary tally remains separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- From the full actual band, construct the terminal sweep and the same
actual isolated DOWN block with its original-family Four budget. -/
theorem q1215_actual_option1_sweep_then_isolated_down
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (full : data.IsFull) (C : data.incidence.Opt1Setup)
    (ordered : ∀ a b : data.incidence.Atom, data.incidence.Parent a b →
      (C.refinement.thinLayer b).Le (C.refinement.thinLayer a))
    (zetaOrdered : C.zetaD.Lt C.zetaU)
    (whole : C.refinement.atomsThinIcc C.zetaD C.zetaU = Finset.univ) :
    let S₀ := Finset.univ \ C.outside
    ∃ (cuts : List data.incidence.Atom) (S : Finset data.incidence.Atom),
      data.incidence.Section15MaintrDegreeTwoRun S₀ S₀ cuts S ∧
      cuts.Nodup ∧ cuts.length ≤ S₀.card ∧ S = S₀ \ cuts.toFinset ∧
      S ⊆ C.band ∧ (∀ a ∈ S, data.incidence.degreeIn S a ≠ 2) ∧
    let A := S ∩ C.isolated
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
      R.fourCount = tally.fourCount ∧ R.fourCount ≤ data.incidence.layerSelectionIsolatedComponentNumber (C.refinement.atomsAtThin C.zetaD)
        (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsThinIoo C.zetaD C.zetaU) ∧
      (∀ sa ∈ R.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
        data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) := by
  intro S₀
  obtain ⟨cuts, S, sweep, nodup, length, remaining, inBand, terminal, _lowerGuard, noBottom⟩ :=
    q1215_option1_inner_sweep_isolated_entry data.incidence wf.linePathWellFormed wf.parentAcyclic
      regular wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts full C ordered whole
  refine ⟨cuts, S, sweep, nodup, length, remaining, inBand, terminal, ?_⟩
  intro A fixed atoms decode B free freeAtoms freeDecode
  obtain ⟨fin, t, f, p, tally, nativeR, R, trace, empty, start, tallyFour, nativeStart, nativeEnd,
    nativeSteps, rStart, rEnd, rSteps, four, _nativeBudget, shapes⟩ :=
    q1215_actual_current_free_down_original_run data wf regular noTwo S A
      Finset.inter_subset_left noBottom
  have budget := q1215_actual_option1_isolated_down_four_bound data wf regular C zetaOrdered
    S inBand noBottom fin t f p trace
  have sourceBudget : R.fourCount ≤
      data.incidence.layerSelectionIsolatedComponentNumber (C.refinement.atomsAtThin C.zetaD)
        (C.refinement.atomsAtThin C.zetaU ∪ C.refinement.atomsThinIoo C.zetaD C.zetaU) :=
    (four.trans tallyFour).le.trans budget
  exact ⟨fin, t, f, p, tally, nativeR, R, trace, empty, start, tallyFour, nativeStart, nativeEnd,
    nativeSteps, rStart, rEnd, rSteps, four, sourceBudget, shapes⟩

end Boltzmann.Molecule.RawIncidence

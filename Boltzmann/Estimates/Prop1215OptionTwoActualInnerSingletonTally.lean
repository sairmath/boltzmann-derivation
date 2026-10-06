module

public import Boltzmann.Estimates.Prop1215OptionTwoTraceSingletonComposition
public import Boltzmann.Estimates.Prop1215OptionTwoActualSourceBudget

/-!
# The actual complete inner tally retains every original V singleton

Use the same source-derived actual component trace and terminal UP.
The terminal lower set is empty, and regional singleton composition
propagates back through every actual step to the literal original V
preimage on the first free output. Cost and no-exceptional fields remain
on this same constructed complete inner tally.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- The actual source producer supplies both its genuine component trace
and one complete inner tally with the exact cost of those native entries
and their terminal UP. No complete inner tally is assumed. -/
theorem q1215_option2_actual_inner_singleton_tally_source_cost
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments) (full : data.IsFull)
    (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer data.layers.bounds) (loHi : lower.Lt upper) (Y : Finset data.incidence.Atom)
    (yMiddle : Y ⊆ R.atomsThinIoo lower upper)
    (forest : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation (R.atomsAtThin lower)) :
    let hbond := wf.linePathWellFormed.bondOrientation
    let V := data.incidence.definition1214LayerV hbond R lower upper Y
    let first := data.incidence.definition1214Option2CutFirst hbond R lower upper Y
    let core := generalCutOutputData data wf first true
    let atoms := generalCutOutputAtomEquiv data wf first true
    ∃ (U : core.incidence.proposition1217UD)
        (last : MoleculeData) (W : last.incidence.proposition1217UD)
        (entries : List (Σ output : MoleculeData, output.incidence.proposition1217Tally))
        (upSteps : List (UpState last.incidence × Finset last.incidence.Atom))
        (upFin : UpState last.incidence) (upT : last.incidence.proposition1217Tally)
        (T : core.incidence.proposition1217Tally),
      U.state = Finset.univ ∧
      U.lower = Finset.univ.filter (fun a => (atoms a).val ∈ V) ∧
      q1215OptionTwoActualComponentTrace core U entries last W
        (data.incidence.definition1214LayerG hbond R lower upper Y) ∧
      W.state = Finset.univ ∧ W.lower = ∅ ∧ W.upper = Finset.univ ∧
      (∀ entry ∈ entries, ∀ sa ∈ entry.2.steps,
        entry.1.incidence.PieceIsThree sa.1 sa.2 ∨ entry.1.incidence.PieceIsFour sa.1 sa.2) ∧
      (entries.map (fun entry => entry.2.fourCount)).sum =
        data.incidence.definition1214LayerG hbond R lower upper Y ∧
      last.incidence.ToyUpRun ⟨Finset.univ, ∅, ∅⟩ upSteps upFin ∧ upFin.remaining = ∅ ∧
      upT.start = Finset.univ ∧ upT.steps = last.incidence.proposition1218UpCutSteps upSteps ∧
      T.start = Finset.univ ∧
      T.fourCount = (entries.map (fun entry => entry.2.fourCount)).sum + upT.fourCount ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      T.fourCount ≤ data.incidence.definition1214LayerG hbond R lower upper Y +
        data.incidence.bondComponentNumber (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper) ∧
      q1215SingletonsOn core.incidence T.steps (Finset.univ.filter (fun a => (atoms a).val ∈ V)) := by
  intro hbond V first core atoms
  obtain ⟨U, last, _wfLast, W, entries, upSteps, upFin, upT,
      uWhole, uLower, _uUpper, execution, wWhole, wLower, wUpper, _regularLast, _noTwoLast,
      valid, fourSum, upRun, upFinish, upStart, upRecorded, _upFour,
      upNoB, upNo44, _upBudget, cost, _good⟩ :=
    q1215_option2_actual_inner_chronology_source_budget data wf regular noTwo full R empty ordered
      lower upper loHi Y yMiddle forest
  have shapes := fun entry member => (valid entry member).2
  have terminalShapes : q1215SingletonsOn last.incidence upT.steps W.lower := by
    intro _ _ a member _
    rw [wLower] at member
    exact False.elim (Finset.notMem_empty a member)
  obtain ⟨T, start, tallyCost, noB, no44, region⟩ :=
    q1215_option2_actual_trace_singleton_tally_compose (generalCutOutputData_isRegular data wf first regular true)
      execution shapes upT upStart upNoB upNo44 terminalShapes
  rw [uLower] at region
  exact ⟨U, last, W, entries, upSteps, upFin, upT, T,
    uWhole, uLower, execution, wWhole, wLower, wUpper, shapes, fourSum,
    upRun, upFinish, upStart, upRecorded, start, tallyCost, noB, no44, tallyCost.trans_le cost, region⟩

end Boltzmann.HardSphere
